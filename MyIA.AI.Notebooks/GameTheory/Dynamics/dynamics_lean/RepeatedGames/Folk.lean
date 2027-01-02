/-
  Jeux répétés — Théorème de Folk (STRETCH)
  =========================================

  Le théorème de Folk (Folk années 1950, formalisé par Fudenberg–Maskin 1986,
  voir aussi Aumann–Shapley 1994 pour l'analogue en temps continu) énonce,
  dans sa version à paiement actualisé :

    Tout profil de paiement faisable et strictement individuellement
    rationnel peut être soutenu comme un équilibre de Nash sous-jeu-parfait
  à la limite quand le facteur d'actualisation δ → 1.

  Ceci est un module STRETCH, optionnel selon l'Issue #4880 (« Folk.lean —
  version minimale du Folk theorem... S'il est scaffoldé, le déclarer
  explicitement comme stretch avec ses sorries comptés — le 0-sorry n'est
  exigé que sur le théorème-phare »).

  La preuve requiert :
  - L'ensemble des paiements faisables est un polytope (fait géométrique sur
    les jeux à n étapes) ;
  - Pour chaque point faisable cible strictement à l'intérieur du polytope
    de rationalité individuelle, construire un profil de stratégies qui
    alterne entre l'action jointe cible et une phase de punition ;
  - Quand δ → 1, le poids sur la phase de punition s'évanouit, donc la
    moyenne actualisée converge vers le paiement cible.

  Ces preuves utilisent la topologie des polytopes, des arguments de points
  extrêmes et de l'optimisation sous contrainte de minmax — substantiellement
  plus difficiles que GrimTrigger. Le dernier `sorry` du module, sur
  `folk_theorem_discounted`, est fermé (30/12/2026, #1453) : la construction
  gloutonne de poids réalise la cible faisable comme paiement MOYEN actualisé,
  à δ fixé, pour tout δ ≥ 3/4.

  Définitions forcées par le type (leçon Lidman L39, PR #4899) :
  `IndividuallyRational` est bornée par `g.P` et `Feasible` est une contrainte
  convexe sur les quatre actions jointes, **de sorte que la correction est
  forcée par le système de types, pas par une quelconque donnée numérique
  citée** (pas de tables de type KnotInfo, pas d'étiquettes de source). La
  cible `folk_theorem_discounted` portait ce `sorry` ; ce qui reste hors
  périmètre est la couche d'équilibre du théorème de Fudenberg–Maskin
  (résistance aux déviations unilatérales) : l'énoncé demande une trajectoire,
  pas un profil de stratégies.
-/

import Mathlib.Tactic

import RepeatedGames.Stage
import RepeatedGames.Discounting
import RepeatedGames.GrimTrigger
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.NhdsWithin
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Basic

open scoped Topology
open Filter

namespace RepeatedGames

/-- Rationalité individuelle : un vecteur de paiement `u` est
    individuellement rationnel si chaque coordonnée excède le paiement de
    minmax du joueur (le pire qu'on puisse imposer à un joueur par les
    autres). Pour une DP à 2 joueurs, c'est simplement `g.P` (on peut forcer
    le joueur ligne à gagner `P` si la colonne fait toujours défaut).
    Forcé par le type via `≥ g.P` (aucune constante citée). -/
def IndividuallyRational (g : PrisonersDilemma) (u_row u_col : ℝ) : Prop :=
  u_row ≥ g.P ∧ u_col ≥ g.P

/-- Faisabilité : un vecteur de paiement est atteignable comme le paiement
    espéré d'une certaine distribution sur les actions jointes. Dans une DP
    2x2, l'ensemble faisable est l'enveloppe convexe des quatre profils de
    paiement `(R, R), (S, T), (T, S), (P, P)`, caractérisée par des poids
    non négatifs sommant à un. Forcé par le type : les formules `g.R`,
    `g.S`, `g.T`, `g.P` sont des projections de la structure
    `PrisonersDilemma`, pas des données numériques externes. -/
def Feasible (g : PrisonersDilemma) (u_row u_col : ℝ) : Prop :=
  ∃ pCC pCD pDC pDD : ℝ,  -- probability weights summing to 1
    pCC + pCD + pDC + pDD = 1 ∧
    pCC ≥ 0 ∧ pCD ≥ 0 ∧ pDC ≥ 0 ∧ pDD ≥ 0 ∧
    u_row = pCC * g.R + pCD * g.S + pDC * g.T + pDD * g.P ∧
    u_col = pCC * g.R + pCD * g.T + pDC * g.S + pDD * g.P

/-- Convexité de l'ensemble faisable (#14990) : toute combinaison convexe de
    deux vecteurs de paiements faisables est faisable. Première brique du
    théorème de Folk — la construction Fudenberg–Maskin interpole entre
    l'action jointe cible et une phase de punition, elle exige donc que
    l'ensemble des paiements réalisables soit stable par barycentre. Preuve
    directe sur l'existentiel `Feasible` (pas de `convexHull` de Mathlib) :
    les poids témoins se combinent en `lam * p + (1 - lam) * q`, qui reste
    non négatif (produits de non négatifs) et somme à un (combinaison affine
    des deux sommes unité). -/
theorem feasible_convex (g : PrisonersDilemma) (lam : ℝ)
    (u1_row u1_col u2_row u2_col : ℝ)
    (h1 : Feasible g u1_row u1_col) (h2 : Feasible g u2_row u2_col)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Feasible g (lam * u1_row + (1 - lam) * u2_row)
                (lam * u1_col + (1 - lam) * u2_col) := by
  obtain ⟨pCC1, pCD1, pDC1, pDD1, hs1, ha1, ha2, ha3, ha4, hr1, hc1⟩ := h1
  obtain ⟨pCC2, pCD2, pDC2, pDD2, hs2, hb1, hb2, hb3, hb4, hr2, hc2⟩ := h2
  have h1l : 0 ≤ 1 - lam := by nlinarith
  refine ⟨lam * pCC1 + (1 - lam) * pCC2, lam * pCD1 + (1 - lam) * pCD2,
    lam * pDC1 + (1 - lam) * pDC2, lam * pDD1 + (1 - lam) * pDD2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination lam * hs1 + (1 - lam) * hs2
  · exact add_nonneg (mul_nonneg hlam ha1) (mul_nonneg h1l hb1)
  · exact add_nonneg (mul_nonneg hlam ha2) (mul_nonneg h1l hb2)
  · exact add_nonneg (mul_nonneg hlam ha3) (mul_nonneg h1l hb3)
  · exact add_nonneg (mul_nonneg hlam ha4) (mul_nonneg h1l hb4)
  · linear_combination lam * hr1 + (1 - lam) * hr2
  · linear_combination lam * hc1 + (1 - lam) * hc2

/-- Paiement actualisé du joueur de référence (ligne) sous une trajectoire
    d'actions conjointes `a` et facteur d'escompte `δ`. Généralise
    `coopValue` / `deviateValue` (cas particuliers stationnaires) à une
    trajectoire arbitraire : `Σ' n, δⁿ · stagePayoff g (a n).1 (a n).2`.
    Le paiement du joueur colonne sous la même trajectoire s'obtient en
    échangeant les composantes de l'action conjointe (voir
    `folk_theorem_discounted`). -/
noncomputable def discountedPayoff (g : PrisonersDilemma) (δ : ℝ)
    (a : ℕ → PDAction × PDAction) : ℝ :=
  ∑' n : ℕ, δ^n * stagePayoff g (a n).1 (a n).2

/-- Equivalence division euclidienne : `n` se decompose en quotient et reste,
    vue comme `ℕ ≃ Σ _ : Fin T, ℕ` (l'indice de fibre est le reste `n % T`,
    l'indice interne le quotient `n / T`). Charriere du changement d'ordre de
    sommation du lemme d'Abel periodique : la serie inconditionnelle sur `ℕ`
    se relit fibre par fibre sur les restes modulo `T`. -/
private def natSigmaFinEquiv {T : ℕ} (hT : 0 < T) : ℕ ≃ Σ _ : Fin T, ℕ where
  toFun n := ⟨⟨n % T, Nat.mod_lt n hT⟩, n / T⟩
  invFun p := p.2 * T + p.1
  left_inv n := by
    show n / T * T + n % T = n
    rw [mul_comm, Nat.div_add_mod n T]
  right_inv p := by
    obtain ⟨⟨k, hk⟩, q⟩ := p
    have h1 : (q * T + k) % T = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have h2 : (q * T + k) / T = q := by
      rw [Nat.mul_comm q T, Nat.mul_add_div hT, Nat.div_eq_of_lt hk, Nat.add_zero]
    have hfin : (⟨(q * T + k) % T, Nat.mod_lt (q * T + k) hT⟩ : Fin T) = ⟨k, hk⟩ :=
      Fin.ext h1
    dsimp only
    rw [hfin, h2]

set_option maxHeartbeats 1000000 in
/-- **Lemme d'Abel periodique -- forme close** (brique « delta vers 1 » du
    theoreme de Folk, fil #15655) : pour une trajectoire periodique de periode
    `T` et un facteur d'escompte `δ` dans `(0, 1)`, le paiement actualise
    NORMALISE `(1 - δ) * discountedPayoff` s'ecrit comme le quotient du bloc de
    periode par la somme geometrique finie du denominateur. La decomposition
    par blocs `n = q * T + r` fait apparaitre la serie geometrique de raison
    `δ ^ T` sur les blocs et le facteur `δ ^ r` intra-bloc : theorematique
    d'Abel discrete, jambe « moyenne » du theoreme verbal de
    Fudenberg-Maskin. Preuve : la serie sur `ℕ` se transporte par l'equivalence
    division euclidienne sur `Σ _ : Fin T, ℕ`, ou chaque fibre (reste fixe,
    quotient croissant) est une serie geometrique de raison `δ ^ T` multipliee
    par le stage du reste ; l'agregat sur les `T` restes est une somme finie. -/
theorem discountedPayoff_periodic_eq (g : PrisonersDilemma) {T : ℕ} (hT : 0 < T)
    (a : ℕ → PDAction × PDAction) (ha : ∀ n, a (n + T) = a n)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (1 - δ) * discountedPayoff g δ a =
      (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
        ∑ i ∈ Finset.range T, δ ^ i := by
  -- (A) periodicite generalisee des stages aux multiples de T
  have hper : ∀ q r : ℕ,
      stagePayoff g (a (q * T + r)).1 (a (q * T + r)).2
        = stagePayoff g (a r).1 (a r).2 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        have hrw : (q + 1) * T + r = q * T + r + T := by ring
        rw [hrw, ha (q * T + r)]
        exact ih
  -- (B) series geometriques de raison delta et delta ^ T
  have h0T : 0 ≤ δ ^ T := pow_nonneg (le_of_lt h0) T
  have h1T : δ ^ T < 1 := pow_lt_one₀ (le_of_lt h0) h1 hT.ne'
  have hgeoT : HasSum (fun m : ℕ => (δ ^ T) ^ m) ((1 - δ ^ T)⁻¹) :=
    hasSum_geometric_of_lt_one h0T h1T
  have hgeoδ : HasSum (fun n : ℕ => δ ^ n) ((1 - δ)⁻¹) :=
    hasSum_geometric_of_lt_one (le_of_lt h0) h1
  -- (C) bornage des stages : stagePayoff ne prend que quatre valeurs
  have hC : ∀ n : ℕ,
      |stagePayoff g (a n).1 (a n).2| ≤ |g.R| + |g.S| + |g.T| + |g.P| := by
    intro n
    rcases a n with ⟨x, y⟩
    cases x <;> cases y <;> simp only [stagePayoff] <;>
      linarith [abs_nonneg g.R, abs_nonneg g.S, abs_nonneg g.T, abs_nonneg g.P]
  -- (D) sommabilite de la serie entiere, par comparaison geometrique
  have hsumS : Summable (fun n : ℕ => δ ^ n * stagePayoff g (a n).1 (a n).2) := by
    refine Summable.of_norm_bounded
      ⟨(1 - δ)⁻¹ * (|g.R| + |g.S| + |g.T| + |g.P|),
        HasSum.mul_right (|g.R| + |g.S| + |g.T| + |g.P|) hgeoδ⟩ ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 n)]
    exact mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (le_of_lt h0) n)
  -- (E) transport du sigma type vers ℕ : la fibre du reste r est geometrique
  have hFe : ∀ n : ℕ,
      (δ ^ T) ^ ((natSigmaFinEquiv hT) n).2 *
          (δ ^ (((natSigmaFinEquiv hT) n).1 : ℕ) *
            stagePayoff g (a (((natSigmaFinEquiv hT) n).1).val).1
              (a (((natSigmaFinEquiv hT) n).1).val).2)
      = δ ^ n * stagePayoff g (a n).1 (a n).2 := by
    intro n
    have hdivmod := Nat.div_add_mod n T
    have hcomm : (n / T) * T + n % T = T * (n / T) + n % T := by ring
    show (δ ^ T) ^ (n / T) * (δ ^ (n % T) *
        stagePayoff g (a (n % T)).1 (a (n % T)).2)
      = δ ^ n * stagePayoff g (a n).1 (a n).2
    have hn : δ ^ n = (δ ^ T) ^ (n / T) * δ ^ (n % T) := by
      rw [← pow_mul, ← pow_add, hdivmod]
    have hst : stagePayoff g (a n).1 (a n).2
        = stagePayoff g (a (n % T)).1 (a (n % T)).2 := by
      have hper' := hper (n / T) (n % T)
      rw [hcomm, hdivmod] at hper'
      exact hper'
    rw [hn, ← mul_assoc, hst]
  -- (F) fibres : pour chaque reste r, serie geometrique de raison delta ^ T
  have hfiber : ∀ r : Fin T, HasSum (fun b : ℕ =>
        (δ ^ T) ^ b * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
      ((1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2)) :=
    fun r => HasSum.mul_right _ hgeoT
  -- (G) agregat sur les T restes (somme finie sur Fin T)
  have hg : HasSum (fun r : Fin T =>
        (1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
      ((1 - δ ^ T)⁻¹ *
        ∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2) := by
    have hg1 := hasSum_fintype (fun r : Fin T =>
      (1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
    rw [Finset.mul_sum]
    exact hg1
  -- (H) sommabilite sur le sigma type, par transport de (D)
  have hsumF : Summable (fun p : Σ _ : Fin T, ℕ =>
      (δ ^ T) ^ (p.2) *
        (δ ^ ((p.1 : ℕ)) * stagePayoff g (a (p.1 : ℕ)).1 (a (p.1 : ℕ)).2)) := by
    rcases hsumS with ⟨A, hA⟩
    refine ⟨A, ((natSigmaFinEquiv hT).hasSum_iff).mp ?_⟩
    show HasSum (fun n : ℕ => (δ ^ T) ^ ((natSigmaFinEquiv hT) n).2 *
        (δ ^ (((natSigmaFinEquiv hT) n).1 : ℕ) *
          stagePayoff g (a (((natSigmaFinEquiv hT) n).1).val).1
            (a (((natSigmaFinEquiv hT) n).1).val).2)) A
    rw [funext hFe]
    exact hA
  -- (I) theoreme de sommation par fibres (Abel discret)
  have hsigma : HasSum (fun p : Σ _ : Fin T, ℕ =>
        (δ ^ T) ^ (p.2) *
          (δ ^ ((p.1 : ℕ)) * stagePayoff g (a (p.1 : ℕ)).1 (a (p.1 : ℕ)).2))
      ((1 - δ ^ T)⁻¹ *
        ∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2) :=
    HasSum.sigma_of_hasSum hg hfiber hsumF
  -- (J) transport final vers ℕ et identification des tsum
  have hE : HasSum (fun n : ℕ =>
        (δ ^ T) ^ ((natSigmaFinEquiv hT) n).2 *
          (δ ^ (((natSigmaFinEquiv hT) n).1 : ℕ) *
            stagePayoff g (a (((natSigmaFinEquiv hT) n).1).val).1
              (a (((natSigmaFinEquiv hT) n).1).val).2))
      ((1 - δ ^ T)⁻¹ *
        ∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2) :=
    ((natSigmaFinEquiv hT).hasSum_iff).mpr hsigma
  rw [funext hFe] at hE
  have htsum := hE.tsum_eq
  -- (K) somme geometrique finie du denominateur
  have hden : (1 - δ) * (∑ i ∈ Finset.range T, δ ^ i) = 1 - δ ^ T := by
    rw [mul_comm]
    exact geom_sum_mul_neg δ T
  -- (L) conclusion
  have hDenpos : 0 < ∑ i ∈ Finset.range T, δ ^ i :=
    Finset.sum_pos (fun i _ => pow_pos h0 i) (⟨0, Finset.mem_range.mpr hT⟩)
  have hne : ∑ i ∈ Finset.range T, δ ^ i ≠ 0 := ne_of_gt hDenpos
  have hfin : (∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2)
      = ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2 :=
    Fin.sum_univ_eq_sum_range (fun n : ℕ => δ ^ n * stagePayoff g (a n).1 (a n).2) T
  have hne2 : 1 - δ ^ T ≠ 0 := by linarith
  rw [show discountedPayoff g δ a =
      ∑' n : ℕ, δ ^ n * stagePayoff g (a n).1 (a n).2 from rfl,
    htsum, hfin]
  rw [eq_div_iff hne]
  have hrearr : (1 - δ) * ((1 - δ ^ T)⁻¹ *
        ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) *
      ∑ i ∈ Finset.range T, δ ^ i
      = ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2 := by
    calc (1 - δ) * ((1 - δ ^ T)⁻¹ *
            ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) *
          ∑ i ∈ Finset.range T, δ ^ i
        = ((1 - δ ^ T)⁻¹ *
            ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) *
            ((1 - δ) * ∑ i ∈ Finset.range T, δ ^ i) := by ring
      _ = ((1 - δ ^ T)⁻¹ *
            ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) *
          (1 - δ ^ T) := by rw [hden]
      _ = (1 - δ ^ T)⁻¹ * ((1 - δ ^ T) *
            ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) := by
          ring
      _ = ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2 := by
          rw [inv_mul_cancel_left₀ hne2]
  rw [hrearr]

set_option maxHeartbeats 1000000 in
/-- **Lemme d'Abel periodique -- convergence vers la moyenne de temps**
    (brique « delta vers 1 » du theoreme de Folk, fil #15655) : quand le
    facteur d'escompte tend vers 1 par valeurs inferieures, le paiement
    actualise normalise d'une trajectoire periodique converge vers la moyenne
    arithmetique des stages sur une periode. C'est la lecture quantitative du
    passage a la limite du theoreme de Folk : les equilibres sustentes par des
    trajectoires periodiques atteignent exactement leur moyenne de temps. -/
theorem discountedPayoff_periodic_tendsto_timeAverage (g : PrisonersDilemma)
    {T : ℕ} (hT : 0 < T) (a : ℕ → PDAction × PDAction) (ha : ∀ n, a (n + T) = a n) :
    Filter.Tendsto (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, stagePayoff g (a n).1 (a n).2) / T)) := by
  -- continuite polynomiale du denominateur et du numerateur
  have hDaux : ∀ T : ℕ, Filter.Tendsto (fun δ : ℝ => ∑ i ∈ Finset.range T, δ ^ i)
      (nhds (1:ℝ)) (nhds (∑ i ∈ Finset.range T, (1:ℝ) ^ i)) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((continuous_id.pow T).tendsto 1)
  have hNaux : ∀ T : ℕ, Filter.Tendsto
      (fun δ : ℝ => ∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2)
      (nhds (1:ℝ))
      (nhds (∑ n ∈ Finset.range T, (1:ℝ) ^ n * stagePayoff g (a n).1 (a n).2)) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add (((continuous_id.pow T).tendsto 1).mul tendsto_const_nhds)
  have hD1 : (∑ i ∈ Finset.range T, (1:ℝ) ^ i) = T := by simp
  have hDne : (∑ i ∈ Finset.range T, (1:ℝ) ^ i) ≠ 0 := by
    rw [hD1]
    exact_mod_cast hT.ne'
  -- limite du quotient (continuite de la division, denominateur non nul en 1)
  have hquot : Filter.Tendsto (fun δ : ℝ =>
        (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, δ ^ i)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, (1:ℝ) ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, (1:ℝ) ^ i)) :=
    ((hNaux T).div (hDaux T) hDne).mono_left nhdsWithin_le_nhds
  -- sur ce filtre, delta est dans (0, 1) : la forme close s'applique
  have heq : (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      =ᶠ[nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1}]
      (fun δ : ℝ =>
        (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, δ ^ i) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact discountedPayoff_periodic_eq g hT a ha hδ.1 hδ.2
  -- transport de la limite du quotient vers la fonction d'origine
  have hfinal : Filter.Tendsto (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, (1:ℝ) ^ n * stagePayoff g (a n).1 (a n).2) / T)) := by
    have h := (tendsto_congr' heq).mpr hquot
    rwa [hD1] at h
  simpa only [one_pow, one_mul] using hfinal
/-- Témoin de réfutation (#15655) : le DP `T = 3, R = 2, P = 1, S = 0` —
lecture positionnelle de `(3, 2, 1, 0)` dans l'ordre des champs `(T, R, P, S)`.
Les quatre axiomes de `PrisonersDilemma` se vérifient par `norm_num` (aucune
donnée numérique citée en aval : tout est porté par la structure). Ce jeu
porte la cible faisable strictement IR `u = (2, 2)` (le sommet coopératif
`(R, R)`), qui réfute l'énoncé non normalisé du théorème de Folk actualisé —
voir `folk_theorem_discounted_unnormalized_refuted`. -/
def folkCounterexample : PrisonersDilemma where
  T := 3
  R := 2
  P := 1
  S := 0
  hTR := by norm_num
  hRP := by norm_num
  hPS := by norm_num
  hPD := by norm_num

/-- Les hypothèses du théorème de Folk sont SATISFAITES par le témoin : pour
`folkCounterexample` (T3, R2, P1, S0), la cible `u = (2, 2)` est
individuellement rationnelle, faisable (le sommet coopératif `(R, R)` : poids
`pCC = 1`, autres nuls) et strictement individuellement rationnelle
(`2 > P`). La réfutation ci-dessous porte donc sur l'énoncé lui-même, pas sur
un artefact d'hypothèse. -/
theorem folkCounterexample_hypotheses :
    IndividuallyRational folkCounterexample 2 2 ∧
      Feasible folkCounterexample 2 2 ∧
      (2 > folkCounterexample.P ∧ 2 > folkCounterexample.P) := by
  refine ⟨⟨?_, ?_⟩, ⟨1, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [folkCounterexample]

/-- Somme des paiements de stage symétrisée sur le jeu témoin : toute paire
de coups rapporte au total au moins `2`. Les quatre cas possibles donnent
`R + R = 4` (coopération), `S + T = 3` et `T + S = 3` (exploitation),
`P + P = 2` (défection mutuelle) — le minimum est le niveau de défection. -/
lemma stage_sum_ge_two (x y : PDAction) :
    2 ≤ stagePayoff folkCounterexample x y + stagePayoff folkCounterexample y x := by
  cases x <;> cases y <;> simp only [stagePayoff, folkCounterexample] <;> norm_num

/-- **Réfutation de l'énoncé NON NORMALISÉ** (#15655). L'ancienne conclusion du
théorème de Folk actualisé — `discountedPayoff g d a = u_row ∧ … = u_col` sur
les séries BRUTES — est FAUSSE, et ce pour n'importe quel seuil `δ_star < 1` :
sur le jeu témoin `folkCounterexample` (T3, R2, P1, S0) et la cible faisable
strictement IR `u = (2, 2)`, aucune trajectoire ne peut réaliser le couple
`(2, 2)` dès que `d > 1/2`.

    Argument (par l'absurde) : chaque profil de stage rapporte au total au
    moins `2` (`stage_sum_ge_two`), donc la somme des deux séries vaut
    `Σ' dⁿ · (p_row + p_col) ≥ 2 · Σ' dⁿ = 2 / (1 - d)`. Si les deux paiements
    actualisés valaient `2` chacun, la somme vaudrait `4` — or `2 / (1 - d) > 4`
    dès que `d > 1/2`. Pour tout `δ_star < 1` on choisit `d = max δ_star (3/4)`
    (qui vérifie `δ_star ≤ d < 1` et `d > 1/2`) et la contradiction éclate.

    Détail technique : chaque série est sommable car sa somme vaut `2 ≠ 0`
    (`tsum_eq_zero_of_not_summable`), ce qui permet `Summable.tsum_add` puis la
    comparaison `Summable.tsum_le_tsum` avec la série géométrique (dé doublée
    `dⁿ + dⁿ` pour rester dans les lemmes de base des sommes infinies). L'énoncé
    corrigé `folk_theorem_discounted` normalise les deux équations par
    `1 - d` : la cible est le paiement MOYEN actualisé, dont la somme vaut
    `u_row + u_col`, compatible avec la minoration en `2`. -/
theorem folk_theorem_discounted_unnormalized_refuted :
    ¬ ∃ (δ_star : ℝ), δ_star < 1 ∧
      ∀ (d : ℝ), d ≥ δ_star → d < 1 →
        ∃ (a : ℕ → PDAction × PDAction),
          discountedPayoff folkCounterexample d a = 2 ∧
          discountedPayoff folkCounterexample d (fun n => ((a n).2, (a n).1)) = 2 := by
  rintro ⟨δ_star, hδs, hall⟩
  have hdl : max δ_star (3 / 4) < 1 := max_lt_iff.mpr ⟨hδs, by norm_num⟩
  obtain ⟨a, ha1, ha2⟩ := hall (max δ_star (3 / 4)) (le_max_left _ _) hdl
  set d := max δ_star (3 / 4)
  have hd0 : (1 / 2 : ℝ) < d := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hdnn : 0 ≤ d := by linarith
  have hs1 : Summable fun n : ℕ =>
      d ^ n * stagePayoff folkCounterexample (a n).1 (a n).2 := by
    by_contra hns
    simp only [discountedPayoff] at ha1
    rw [tsum_eq_zero_of_not_summable hns] at ha1
    norm_num at ha1
  have hs2 : Summable fun n : ℕ =>
      d ^ n * stagePayoff folkCounterexample (a n).2 (a n).1 := by
    by_contra hns
    simp only [discountedPayoff] at ha2
    rw [tsum_eq_zero_of_not_summable hns] at ha2
    norm_num at ha2
  have h4 : discountedPayoff folkCounterexample d a
      + discountedPayoff folkCounterexample d (fun n => ((a n).2, (a n).1)) = 4 := by
    rw [ha1, ha2]; norm_num
  have hgeo : Summable fun n : ℕ => d ^ n := summable_geometric_of_lt_one hdnn hdl
  have hlb : ∀ n : ℕ, d ^ n + d ^ n
      ≤ d ^ n * stagePayoff folkCounterexample (a n).1 (a n).2
        + d ^ n * stagePayoff folkCounterexample (a n).2 (a n).1 := by
    intro n
    have hp : 2 ≤ stagePayoff folkCounterexample (a n).1 (a n).2
        + stagePayoff folkCounterexample (a n).2 (a n).1 :=
      stage_sum_ge_two (a n).1 (a n).2
    have hdn : 0 ≤ d ^ n := pow_nonneg (by linarith) n
    calc d ^ n + d ^ n = d ^ n * 2 := by ring
      _ ≤ d ^ n * (stagePayoff folkCounterexample (a n).1 (a n).2
          + stagePayoff folkCounterexample (a n).2 (a n).1) :=
        mul_le_mul_of_nonneg_left hp hdn
      _ = d ^ n * stagePayoff folkCounterexample (a n).1 (a n).2
          + d ^ n * stagePayoff folkCounterexample (a n).2 (a n).1 := by ring
  have hbound : 2 / (1 - d) ≤ discountedPayoff folkCounterexample d a
      + discountedPayoff folkCounterexample d (fun n => ((a n).2, (a n).1)) := by
    have hgeo' : ∑' n : ℕ, (d ^ n + d ^ n) = 2 / (1 - d) := by
      rw [Summable.tsum_add hgeo hgeo, tsum_geometric_of_lt_one hdnn hdl]; ring
    rw [← hgeo']
    simp only [discountedPayoff]
    calc ∑' n : ℕ, (d ^ n + d ^ n)
        ≤ ∑' n : ℕ, (d ^ n * stagePayoff folkCounterexample (a n).1 (a n).2
          + d ^ n * stagePayoff folkCounterexample (a n).2 (a n).1) :=
        Summable.tsum_le_tsum hlb (hgeo.add hgeo) (hs1.add hs2)
      _ = ∑' n : ℕ, d ^ n * stagePayoff folkCounterexample (a n).1 (a n).2
          + ∑' n : ℕ, d ^ n * stagePayoff folkCounterexample (a n).2 (a n).1 :=
        Summable.tsum_add hs1 hs2
  rw [h4] at hbound
  have h1pos : 0 < 1 - d := by linarith
  rw [div_le_iff₀ h1pos] at hbound
  ring_nf at hbound
  have h4d : (2 : ℝ) < 4 * d := by
    have hmul := mul_lt_mul_of_pos_left hd0 (show (0 : ℝ) < 4 by norm_num)
    norm_num at hmul
    exact hmul
  linarith

/-! ## Construction gloutonne de poids (preuve de `folk_theorem_discounted`)

À facteur d'actualisation `d` fixé, on cherche une trajectoire dont le paiement
moyen actualisé `(1 - d) * ∑' k, d ^ k * f (a k)` vaille exactement
`∑ i, w₀ i * f i` pour toute fonction de paiement `f` sur les quatre sommets,
où `w₀` est la distribution de faisabilité. L'idée : distribuer `w₀` pas à pas.
On part de `weightSeq d w₀ 0 = w₀` et, à chaque pas, on prélève `(1 - d)` sur
l'indice de poids résiduel maximal (`pickMax`) avant de renormaliser par `d`.
Ci-dessous, `w n i` abrège `weightSeq d w₀ n i` :

    weightSeq d w₀ (n + 1) i = (w n i - (1 - d) * [i = pickMax (w n)]) / d.

Trois faits portent la preuve : la somme des poids résiduels vaut `1` à chaque
pas (`weightSeq_sum`) ; pour `d ≥ 3/4` les poids restent non négatifs
(`weightSeq_nonneg` : le poids maximal vaut au moins `1/4`, et le prélèvement
`1 - d` au plus `1/4`) ; le terme résiduel `d ^ n * ∑ i, w n i * f i` tend vers
`0` (`residual_tendsto_zero`). La trajectoire `n ↦ actionOf (pickMax (w n))` a
alors exactement `w₀` pour distribution de visite actualisée (`limit_identity`,
appliqué aux indicatrices des sommets).

C'est un argument de mot équilibré (balayage glouton), sans topologie de
polytope : il construit une trajectoire qui réalise la cible, pas un équilibre.
-/

/-- Indice d'un poids maximal de `w` : un seul indice, choisi une fois pour toutes. -/
private noncomputable def pickMax (w : Fin 4 → ℝ) : Fin 4 :=
  Classical.choose (Finset.exists_max_image Finset.univ w Finset.univ_nonempty)

private theorem pickMax_spec (w : Fin 4 → ℝ) : ∀ i : Fin 4, w i ≤ w (pickMax w) := by
  intro i
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ w Finset.univ_nonempty)).2 i
    (Finset.mem_univ i)

/-- Poids résiduels après `n` pas : à chaque pas, on prélève `(1 - d)` sur l'indice de poids maximal, puis on renormalise par `d`. -/
private noncomputable def weightSeq (d : ℝ) (w₀ : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => w₀
  | n + 1 => fun i =>
      (weightSeq d w₀ n i - (1 - d) * (if i = pickMax (weightSeq d w₀ n) then 1 else 0)) / d

private theorem weightSeq_zero (d : ℝ) (w₀ : Fin 4 → ℝ) : weightSeq d w₀ 0 = w₀ := rfl

private theorem weightSeq_succ (d : ℝ) (w₀ : Fin 4 → ℝ) (n : ℕ) (i : Fin 4) :
    weightSeq d w₀ (n + 1) i =
      (weightSeq d w₀ n i - (1 - d) *
        (if i = pickMax (weightSeq d w₀ n) then 1 else 0)) / d := rfl

/-- Invariant de somme : les poids résiduels totalisent `1` à chaque pas. -/
private theorem weightSeq_sum (d : ℝ) (w₀ : Fin 4 → ℝ) (hd : d ≠ 0)
    (hw₀ : ∑ i, w₀ i = 1) : ∀ n, ∑ i, weightSeq d w₀ n i = 1 := by
  intro n
  induction n with
  | zero => exact hw₀
  | succ n ih =>
      simp only [weightSeq_succ]
      rw [← Finset.sum_div]
      have hsum : ∑ i : Fin 4, (weightSeq d w₀ n i - (1 - d) *
          (if i = pickMax (weightSeq d w₀ n) then 1 else 0))
          = 1 - (1 - d) := by
        rw [Finset.sum_sub_distrib, ih]
        have hite : ∑ i : Fin 4, (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0) = 1 := by
          rw [Finset.sum_ite_eq' Finset.univ (pickMax (weightSeq d w₀ n)) (fun _ => (1:ℝ))]
          simp
        rw [← Finset.mul_sum, hite, mul_one]
      rw [hsum]
      field_simp
      ring
/-- Invariant de signe : pour `3/4 ≤ d < 1`, les poids résiduels restent non négatifs — le poids maximal vaut au moins `1/4`, et le prélèvement `1 - d` au plus `1/4`. -/
private theorem weightSeq_nonneg (d : ℝ) (w₀ : Fin 4 → ℝ)
    (hd0 : 0 < d) (hd1 : d < 1) (hd34 : (3:ℝ)/4 ≤ d)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (hwsum : ∑ i, w₀ i = 1) :
    ∀ n i, 0 ≤ weightSeq d w₀ n i := by
  intro n
  induction n with
  | zero => intro i; exact hw₀ i
  | succ n ih =>
      intro i
      rw [weightSeq_succ]
      by_cases hpi : i = pickMax (weightSeq d w₀ n)
      · rw [if_pos hpi]
        have hmax : (1:ℝ)/4 ≤ weightSeq d w₀ n (pickMax (weightSeq d w₀ n)) := by
          have hsum := weightSeq_sum d w₀ (ne_of_gt hd0) hwsum n
          have hle : ∀ j, weightSeq d w₀ n j ≤ weightSeq d w₀ n (pickMax (weightSeq d w₀ n)) :=
            fun j => pickMax_spec _ j
          have hcard : (∑ j : Fin 4, weightSeq d w₀ n j)
              ≤ 4 * weightSeq d w₀ n (pickMax (weightSeq d w₀ n)) := by
            calc ∑ j, weightSeq d w₀ n j
                ≤ ∑ _j : Fin 4, weightSeq d w₀ n (pickMax (weightSeq d w₀ n)) :=
                  Finset.sum_le_sum (fun j _ => hle j)
              _ = 4 * weightSeq d w₀ n (pickMax (weightSeq d w₀ n)) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          linarith
        have hsub : 0 ≤ weightSeq d w₀ n i - (1 - d) * 1 := by
          rw [hpi, mul_one]
          linarith
        exact div_nonneg hsub (le_of_lt hd0)
      · rw [if_neg hpi]
        simp only [mul_zero, sub_zero]
        exact div_nonneg (ih i) (le_of_lt hd0)

/-- Un pas de la récurrence, lu dans l'autre sens : `w n i = (1 - d) * [i = pickMax (w n)] + d * w (n + 1) i`. -/
private theorem residual_identity (d : ℝ) (w₀ : Fin 4 → ℝ) (hd : d ≠ 0) :
    ∀ n i, weightSeq d w₀ n i
        = (1 - d) * (if i = pickMax (weightSeq d w₀ n) then 1 else 0)
          + d * weightSeq d w₀ (n + 1) i := by
  intro n i
  rw [weightSeq_succ]
  field_simp
  ring

/-- Le poids initial est la somme actualisée des prélèvements déjà faits, plus le résidu `d ^ n * w n`. -/
private theorem residual_formula (d : ℝ) (w₀ : Fin 4 → ℝ) (hd : d ≠ 0) :
    ∀ n, w₀ = fun i => (1 - d) * ∑ k ∈ Finset.range n, d ^ k *
          (if i = pickMax (weightSeq d w₀ k) then (1:ℝ) else 0)
        + d ^ n * weightSeq d w₀ n i := by
  intro n
  induction n with
  | zero => simp [weightSeq_zero]
  | succ n ih =>
      ext i
      have hri := residual_identity d w₀ hd n i
      have ihn := congrFun ih i
      rw [ihn, hri]
      simp only [Finset.sum_range_succ]
      ring

/-- Action jointe correspondant au sommet `i : Fin 4` (ordre : CC, CD, DC, DD). -/
private def actionOf : Fin 4 → PDAction × PDAction
  | ⟨0, _⟩ => (PDAction.cooperate, PDAction.cooperate)
  | ⟨1, _⟩ => (PDAction.cooperate, PDAction.defect)
  | ⟨2, _⟩ => (PDAction.defect, PDAction.cooperate)
  | _ => (PDAction.defect, PDAction.defect)

/-- Paiement de stage du joueur ligne sur le sommet `i`. -/
private def payoffRowOf (g : PrisonersDilemma) (i : Fin 4) : ℝ :=
  stagePayoff g (actionOf i).1 (actionOf i).2
/-- Paiement de stage du joueur colonne sur le sommet `i`. -/
private def payoffColOf (g : PrisonersDilemma) (i : Fin 4) : ℝ :=
  stagePayoff g (actionOf i).2 (actionOf i).1

private lemma actionOf_zero : actionOf 0 = (PDAction.cooperate, PDAction.cooperate) := rfl
private lemma actionOf_one : actionOf 1 = (PDAction.cooperate, PDAction.defect) := rfl
private lemma actionOf_two : actionOf 2 = (PDAction.defect, PDAction.cooperate) := rfl
private lemma actionOf_three : actionOf 3 = (PDAction.defect, PDAction.defect) := rfl

private lemma payoffRowOf_values (g : PrisonersDilemma) :
    payoffRowOf g 0 = g.R ∧ payoffRowOf g 1 = g.S ∧
    payoffRowOf g 2 = g.T ∧ payoffRowOf g 3 = g.P := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [payoffRowOf, actionOf_zero, actionOf_one, actionOf_two, actionOf_three, stagePayoff]

private lemma payoffColOf_values (g : PrisonersDilemma) :
    payoffColOf g 0 = g.R ∧ payoffColOf g 1 = g.T ∧
    payoffColOf g 2 = g.S ∧ payoffColOf g 3 = g.P := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [payoffColOf, actionOf_zero, actionOf_one, actionOf_two, actionOf_three, stagePayoff]

/-- Identité de paiement finie pour un paiement arbitraire `f : Fin 4 → ℝ`. -/
private theorem finite_identity (g : PrisonersDilemma) (d : ℝ) (w₀ : Fin 4 → ℝ)
    (hd : d ≠ 0) (f : Fin 4 → ℝ) (n : ℕ) :
    (1 - d) * ∑ k ∈ Finset.range n, d ^ k * f (pickMax (weightSeq d w₀ k))
      + d ^ n * ∑ i, weightSeq d w₀ n i * f i
    = ∑ i, w₀ i * f i := by
  induction n with
  | zero => simp [weightSeq_zero]
  | succ n ih =>
      have step : ∑ i, weightSeq d w₀ n i * f i
          = (1 - d) * f (pickMax (weightSeq d w₀ n))
            + d * ∑ i, weightSeq d w₀ (n + 1) i * f i := by
        have h1 : ∑ i, weightSeq d w₀ n i * f i
            = ∑ i, ((1 - d) * (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0)
                + d * weightSeq d w₀ (n + 1) i) * f i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [residual_identity d w₀ hd n i]
        rw [h1]
        have h2 : ∑ i, ((1 - d) * (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0)
                + d * weightSeq d w₀ (n + 1) i) * f i
            = ∑ i, ((1 - d) * (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0) * f i)
              + ∑ i, (d * weightSeq d w₀ (n + 1) i) * f i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _; ring
        rw [h2]
        have hite : ∑ i, ((1 - d) * (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0) * f i)
            = (1 - d) * f (pickMax (weightSeq d w₀ n)) := by
          have hterm : ∀ i ∈ Finset.univ,
              ((1 - d) * (if i = pickMax (weightSeq d w₀ n) then (1:ℝ) else 0) * f i)
              = if i = pickMax (weightSeq d w₀ n)
                then (1 - d) * f (pickMax (weightSeq d w₀ n)) else 0 := by
            intro i _; by_cases hi : i = pickMax (weightSeq d w₀ n) <;> simp [hi]
          rw [Finset.sum_congr rfl hterm]
          rw [Finset.sum_ite_eq' Finset.univ (pickMax (weightSeq d w₀ n))
            (fun _ => (1 - d) * f (pickMax (weightSeq d w₀ n)))]
          simp
        rw [hite]
        have hterm2 : ∀ i ∈ Finset.univ,
            (d * weightSeq d w₀ (n + 1) i) * f i
            = d * (weightSeq d w₀ (n + 1) i * f i) := by
          intro i _; ring
        rw [Finset.sum_congr rfl hterm2, Finset.mul_sum]
      simp only [Finset.sum_range_succ, pow_succ, mul_add]
      linear_combination ih - d ^ n * step

/-- Le résidu est borné : les poids sont non négatifs et somment à 1. -/
private theorem residual_bound (d : ℝ) (w₀ : Fin 4 → ℝ) (hd0 : 0 < d) (hd1 : d < 1)
    (hd34 : (3:ℝ)/4 ≤ d) (hw₀ : ∀ i, 0 ≤ w₀ i) (hwsum : ∑ i, w₀ i = 1)
    (f : Fin 4 → ℝ) (n : ℕ) :
    |∑ i, weightSeq d w₀ n i * f i| ≤ |f 0| + |f 1| + |f 2| + |f 3| := by
  have hnonneg : ∀ i, 0 ≤ weightSeq d w₀ n i :=
    fun i => weightSeq_nonneg d w₀ hd0 hd1 hd34 hw₀ hwsum n i
  have hsum1 := weightSeq_sum d w₀ (ne_of_gt hd0) hwsum n
  have hle : ∀ i, |f i| ≤ |f 0| + |f 1| + |f 2| + |f 3| := by
    intro i
    have h := Finset.single_le_sum (f := fun j => |f j|)
      (fun j _ => abs_nonneg (f j)) (Finset.mem_univ i)
    rwa [Fin.sum_univ_four] at h
  calc |∑ i, weightSeq d w₀ n i * f i|
      ≤ ∑ i, |weightSeq d w₀ n i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, weightSeq d w₀ n i * |f i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hnonneg i)]
    _ ≤ (|f 0| + |f 1| + |f 2| + |f 3|) * ∑ i, weightSeq d w₀ n i := by
        calc ∑ i, weightSeq d w₀ n i * |f i|
            ≤ ∑ i, weightSeq d w₀ n i * (|f 0| + |f 1| + |f 2| + |f 3|) :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hnonneg i))
          _ = (|f 0| + |f 1| + |f 2| + |f 3|) * ∑ i, weightSeq d w₀ n i := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _; ring
    _ = |f 0| + |f 1| + |f 2| + |f 3| := by rw [hsum1, mul_one]
/-- Sommabilité : chaque paiement de la trajectoire est borné par `d ^ k * ∑ i, |f i|`. -/
private theorem summable_pickMax {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (w₀ : Fin 4 → ℝ) (f : Fin 4 → ℝ) :
    Summable (fun k : ℕ => d ^ k * f (pickMax (weightSeq d w₀ k))) := by
  have hgeo : HasSum (fun k : ℕ => d ^ k) ((1 - d)⁻¹) :=
    hasSum_geometric_of_lt_one (le_of_lt hd0) hd1
  have hB : ∀ j : Fin 4, |f j| ≤ ∑ i, |f i| := by
    intro j
    exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ j)
  refine Summable.of_norm_bounded ⟨(1 - d)⁻¹ * (∑ i, |f i|),
    HasSum.mul_right (∑ i, |f i|) hgeo⟩ ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hd0 k)]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (le_of_lt hd0) k)

/-- Le terme résiduel `d ^ n * ∑ i, w n i * f i` tend vers `0`. -/
private theorem residual_tendsto_zero {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hd34 : (3 : ℝ) / 4 ≤ d) (w₀ : Fin 4 → ℝ) (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hwsum : ∑ i, w₀ i = 1) (f : Fin 4 → ℝ) :
    Filter.Tendsto (fun n : ℕ => d ^ n * ∑ i, weightSeq d w₀ n i * f i)
      Filter.atTop (nhds 0) := by
  set B : ℝ := |f 0| + |f 1| + |f 2| + |f 3| with hB
  have hbound : ∀ n : ℕ,
      ‖d ^ n * ∑ i, weightSeq d w₀ n i * f i‖ ≤ d ^ n * B := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hd0 n)]
    exact mul_le_mul_of_nonneg_left
      (residual_bound d w₀ hd0 hd1 hd34 hw₀ hwsum f n) (pow_nonneg (le_of_lt hd0) n)
  have hlim : Filter.Tendsto (fun n : ℕ => d ^ n * B) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |d| < 1 by
      rw [abs_of_pos hd0]; exact hd1)).mul_const B
    simpa using h
  exact squeeze_zero_norm hbound hlim

/-- Identité limite : pour toute fonction de paiement `f` sur les sommets, le paiement moyen actualisé de la trajectoire `n ↦ pickMax (weightSeq d w₀ n)` vaut exactement `∑ i, w₀ i * f i`. -/
private theorem limit_identity (g : PrisonersDilemma) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hd34 : (3 : ℝ) / 4 ≤ d) (w₀ : Fin 4 → ℝ) (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hwsum : ∑ i, w₀ i = 1) (f : Fin 4 → ℝ) :
    (1 - d) * (∑' k : ℕ, d ^ k * f (pickMax (weightSeq d w₀ k)))
      = ∑ i, w₀ i * f i := by
  have hsum := summable_pickMax hd0 hd1 w₀ f
  have hlim1 : Filter.Tendsto
      (fun n : ℕ => (1 - d) * ∑ k ∈ Finset.range n, d ^ k * f (pickMax (weightSeq d w₀ k)))
      Filter.atTop (nhds ((1 - d) * ∑' k : ℕ, d ^ k * f (pickMax (weightSeq d w₀ k)))) :=
    hsum.hasSum.tendsto_sum_nat.const_mul (1 - d)
  have hlim2 : Filter.Tendsto
      (fun n : ℕ => (1 - d) * ∑ k ∈ Finset.range n, d ^ k * f (pickMax (weightSeq d w₀ k))
        + d ^ n * ∑ i, weightSeq d w₀ n i * f i)
      Filter.atTop
        (nhds ((1 - d) * ∑' k : ℕ, d ^ k * f (pickMax (weightSeq d w₀ k)) + 0)) :=
    hlim1.add (residual_tendsto_zero hd0 hd1 hd34 w₀ hw₀ hwsum f)
  have heq : (fun n : ℕ => (1 - d) * ∑ k ∈ Finset.range n, d ^ k * f (pickMax (weightSeq d w₀ k))
        + d ^ n * ∑ i, weightSeq d w₀ n i * f i)
      = fun _ => ∑ i, w₀ i * f i := by
    funext n
    exact finite_identity g d w₀ (ne_of_gt hd0) f n
  rw [heq] at hlim2
  have hconst : Filter.Tendsto (fun _ : ℕ => ∑ i, w₀ i * f i) Filter.atTop
      (nhds (∑ i, w₀ i * f i)) := tendsto_const_nhds
  have huniq := tendsto_nhds_unique hlim2 hconst
  simpa using huniq


/-- Le théorème de Folk ACTUALISÉ (Fudenberg–Maskin 1986, simplifié pour 2x2),
    forme NORMALISÉE (#15655) :

      Pour tout paiement faisable strictement individuellement rationnel
      `u = (u_row, u_col)`, il existe δ* < 1 tel que pour tout δ ∈ [δ*, 1) le
      vecteur `u` est réalisé comme paiement MOYEN actualisé d'une trajectoire
      d'actions conjointes — chaque équation porte le facteur `1 - d` :
      `(1 - d) · Σ' dⁿ · payoff = u`.

    La normalisation n'est pas décorative : l'énoncé BRUT
    (`discountedPayoff … = u` sans facteur) est réfuté formellement par
    `folk_theorem_discounted_unnormalized_refuted` ci-dessus — sur le jeu
    témoin (T3, R2, P1, S0) et la cible faisable strictement IR (2, 2), la
    somme des deux séries est minorée par `2 / (1 - d) > 4` dès que `d > 1/2`,
    donc aucune trajectoire ne peut réaliser le couple brut près de 1. Le
    paiement MOYEN, lui, échappe à la réfutation : sa somme vaut
    `u_row + u_col`, dans la plage permise par la minoration.

    La conclusion est une **équation réelle** (`(1 - d) * discountedPayoff …
    = u_row ∧ … = u_col`), pas un `True` : pour chaque δ ∈ [δ*, 1), elle demande
    une trajectoire dont le paiement moyen actualisé réalise EXACTEMENT le
    vecteur cible. Ne PAS fermer sur `True` : la conclusion étant alors triviale,
    une preuve vide produirait un « −1 » sans mathématique (leçon #10188).

    Preuve (fermeture #1453, 30/12/2026) : construction gloutonne de poids,
    décrite dans la section du même nom. Les poids de faisabilité
    `w₀ = (pCC, pCD, pDC, pDD)` sont distribués pas à pas (`weightSeq`) : à
    chaque pas on prélève `(1 - d)` sur le poids résiduel le plus grand
    (`pickMax`), puis on renormalise par `d`. Pour `d ≥ 3/4` le prélèvement ne
    dépasse jamais le poids maximal (qui vaut au moins `1/4`), donc les poids
    restent non négatifs ; `limit_identity` en tire que la trajectoire qui joue
    le sommet choisi a pour paiement moyen actualisé `∑ i, w₀ i * f i`, pour
    toute fonction de paiement `f` sur les quatre sommets. D'où `δ* = 3/4`,
    pour la ligne (`f = payoffRowOf`) comme pour la colonne (`f = payoffColOf`).

    Deux limites de l'énoncé, à lire avant de citer le théorème. Il demande une
    **trajectoire**, pas un profil de stratégies : la résistance à la déviation
    unilatérale (sustainment comme SPNE) reste le mur Fudenberg–Maskin complet,
    hors périmètre de ce grain (cf `grim_trigger_sustains_iff` pour le cas
    particulier grim trigger, prouvé). Et la preuve n'utilise ni
    `IndividuallyRational` ni l'hypothèse « strict IR », qui servent à placer la
    cible dans la version équilibre du théorème. -/
theorem folk_theorem_discounted (g : PrisonersDilemma) :
    ∀ (u_row u_col : ℝ),
      IndividuallyRational g u_row u_col →
      Feasible g u_row u_col →
      u_row > g.P ∧ u_col > g.P →  -- strict IR
      ∃ (δ_star : ℝ), δ_star < 1 ∧
        ∀ (d : ℝ), d ≥ δ_star → d < 1 →
          ∃ (a : ℕ → PDAction × PDAction),
            (1 - d) * discountedPayoff g d a = u_row ∧
            (1 - d) * discountedPayoff g d (fun n => ((a n).2, (a n).1)) = u_col := by
  -- Énoncé normalisé (2026-09-13, #15655) : facteur `1 - d` sur les DEUX
  -- équations — c'est le paiement MOYEN actualisé, la conclusion standard de
  -- Fudenberg–Maskin. L'ancienne conclusion non normalisée était FAUSSE :
  -- réfutée formellement par `folk_theorem_discounted_unnormalized_refuted`
  -- (témoin T3/R2/P1/S0, u = (2, 2) : chaque stage rapporte au total ≥ 2,
  -- donc la somme des deux séries ≥ 2 / (1 - d) > 4 = u_row + u_col dès que
  -- d > 1/2 — aucune trajectoire ne réalise le couple brut près de 1).
  --
  -- Preuve (fermeture #1453) : construction gloutonne de poids, section
  -- « Construction gloutonne de poids » ci-dessus. Les poids de faisabilité
  -- w₀ = (pCC, pCD, pDC, pDD) sont distribués pas à pas par `weightSeq` : à
  -- chaque pas on prélève (1 - d) sur le poids résiduel le plus grand
  -- (`pickMax`), puis on renormalise par d. Pour d ≥ 3/4 le prélèvement ne
  -- dépasse jamais le poids maximal (au moins 1/4), les poids restent donc
  -- non négatifs, et `limit_identity` donne le paiement moyen actualisé de
  -- la trajectoire jouée : ∑ i, w₀ i * f i, pour toute fonction de paiement f.
  -- D'où δ* = 3/4, appliqué à `payoffRowOf` (ligne) et `payoffColOf` (colonne).
  --
  -- Bord d'énoncé réparé (2026-08-15) : l'ancien quantificateur « ∀ d ≥ δ* »
  -- (sans borne d < 1) rendait le théorème FAUX — à d ≥ 1 les séries
  -- ∑' d^n · payoff divergent et `tsum` vaut 0 (valeur junk), si bien qu'aucun
  -- u ≠ 0 n'est réalisable (témoin : g = ⟨3, 2, 1, 0⟩, u = (2, 2), d = 2).
  -- La borne « d < 1 » répare sans renforcer : le prouveur choisit δ* ≥ 0,
  -- donc d ∈ [δ*, 1) ⊆ [0, 1) et les séries convergent absolument.
  intro u_row u_col _hir hfeas _hstrict
  obtain ⟨pCC, pCD, pDC, pDD, hsum, hpCC, hpCD, hpDC, hpDD, hr, hc⟩ := hfeas
  refine ⟨3 / 4, by norm_num, ?_⟩
  intro d hd_ge hd_lt
  have hd0 : 0 < d := by linarith
  have hd34 : (3 : ℝ) / 4 ≤ d := hd_ge
  set w₀ : Fin 4 → ℝ := fun i =>
    if i = 0 then pCC else if i = 1 then pCD else if i = 2 then pDC else pDD with hw₀def
  have hw₀ : ∀ i, 0 ≤ w₀ i := by
    intro i
    fin_cases i <;> simp [hw₀def, hpCC, hpCD, hpDC, hpDD]
  have hwsum : ∑ i, w₀ i = 1 := by
    rw [Fin.sum_univ_four]
    simp [hw₀def, hsum]
  refine ⟨fun n => actionOf (pickMax (weightSeq d w₀ n)), ?_, ?_⟩
  · have hlim := limit_identity g hd0 hd_lt hd34 w₀ hw₀ hwsum (payoffRowOf g)
    have hdp : discountedPayoff g d (fun n => actionOf (pickMax (weightSeq d w₀ n)))
        = ∑' k : ℕ, d ^ k * payoffRowOf g (pickMax (weightSeq d w₀ k)) := by
      unfold discountedPayoff payoffRowOf
      rfl
    rw [hdp, hlim]
    rw [Fin.sum_univ_four]
    obtain ⟨v0, v1, v2, v3⟩ := payoffRowOf_values g
    rw [v0, v1, v2, v3]
    simp only [hw₀def]
    simp
    exact hr.symm
  · show (1 - d) * discountedPayoff g d
        (fun n => ((actionOf (pickMax (weightSeq d w₀ n))).2,
                   (actionOf (pickMax (weightSeq d w₀ n))).1)) = u_col
    have hlim := limit_identity g hd0 hd_lt hd34 w₀ hw₀ hwsum (payoffColOf g)
    have hdp : discountedPayoff g d
        (fun n => ((actionOf (pickMax (weightSeq d w₀ n))).2,
                   (actionOf (pickMax (weightSeq d w₀ n))).1))
        = ∑' k : ℕ, d ^ k * payoffColOf g (pickMax (weightSeq d w₀ k)) := by
      unfold discountedPayoff payoffColOf
      rfl
    rw [hdp, hlim]
    rw [Fin.sum_univ_four]
    obtain ⟨v0, v1, v2, v3⟩ := payoffColOf_values g
    rw [v0, v1, v2, v3]
    simp only [hw₀def]
    simp
    exact hc.symm

/-- Cas limite δ = 0 : sans poids sur le futur, les valeurs actualisées se
    réduisent aux paiements de stage — le jeu répété collapse au jeu one-shot.
    C'est le cas frontière du théorème de Folk (le seul équilibre de Nash
    one-shot est (Défection, Défection) de paiement (P, P)) et il ancre la
    construction. Prouvé : formes closes de `coopValue` / `deviateValue` en
    δ = 0 (`coopValue R 0 = R / (1 − 0) = R`, `deviateValue T P 0 = T + 0 = T`). -/
theorem folk_theorem_boundary (g : PrisonersDilemma) :
    coopValue g.R 0 = g.R ∧ coopValue g.P 0 = g.P ∧ deviateValue g.T g.P 0 = g.T := by
  simp [coopValue, deviateValue]

end RepeatedGames
