import Mathlib.Tactic

import RepeatedGames.Stage_en
import RepeatedGames.Discounting_en
import RepeatedGames.GrimTrigger_en
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.NhdsWithin
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Basic

/-!
  Folk Theorem (STRETCH) — EN sibling
  ===================================

  English mirror of `RepeatedGames/Folk.lean` (FR-first canonical).
  Convention i18n Lean ratified by ai-01 (2026-07-04, #4980 comment-4881909354):
  distinct `.lean` files FR + EN siblings in the same lake, both compile.
  Drift-CI detectable: non-docstring content byte-identical between siblings.

  Methodological note: manual translation of the FR canonical (no historical
  pre-Option-A EN source to recover; FR-first file since origin).

  Namespace sibling: `RepeatedGames_en` (the FR canonical stays
  `RepeatedGames`). Shared types `PrisonersDilemma`, `PDAction` are defined
  in `Stage_en.lean` under `namespace RepeatedGames_en` and consumed via
  `import RepeatedGames.Stage_en`; every higher-level EN sibling of this
  series resolves them through `open RepeatedGames_en`. Field
  projections `g.P`/`g.R`/`g.S`/`g.T` are structure-field access
  (not namespace dot-notation), hence unaffected by the open.

  See #4980. Part of #4208 (axe E).
-/

/-!
  Repeated Games - Folk Theorem (STRETCH)
  ========================================

  The Folk theorem (Folk 1950s, formally Fudenberg–Maskin 1986, see also
  Aumann–Shapley 1994 for the continuous-time analogue) states, in its
  discounted payoff version:

    Every feasible payoff profile that is strictly individually rational can
    be sustained as a subgame-perfect Nash equilibrium in the limit as the
  discount factor δ → 1.

  This is a STRETCH module, optional per Issue #4880 ("Folk.lean — minimal
  version of the Folk theorem... If scaffolded, declare it explicitly as
  stretch with its sorries counted — 0-sorry is required only on the
  flagship theorem").

  The proof requires:
  - The set of feasible payoffs is a polytope (geometric fact over n-stage
    games);
  - For each target feasible point strictly inside the individual-rational
    polytope, construct a strategy profile that alternates between the
    target joint action and a punishment phase;
  - As δ → 1, the weight on the punishment phase vanishes, so the discounted
    average converges to the target payoff.

  These proofs use polytope topology, extreme-point arguments, and
  minmax-constrained optimization — substantially harder than GrimTrigger.
  The module's last `sorry`, on `folk_theorem_discounted`, is closed
  (2026-12-30, #1453): the greedy weight construction realizes the feasible
  target as a discounted MEAN payoff, at a fixed δ, for every δ ≥ 3/4.

  Type-forced definitions (lesson Lidman L39, PR #4899): `IndividuallyRational`
  is bounded by `g.P` and `Feasible` is a convex constraint on the four joint
  actions, **so correctness is forced by the type system, not by any cited
  numerical data** (no KnotInfo-style tables, no source labels). The target
  `folk_theorem_discounted` carried that `sorry`; what stays out of scope is
  the equilibrium layer of the Fudenberg–Maskin theorem (resistance to
  unilateral deviations): the statement asks for a trajectory, not a strategy
  profile.
-/

namespace RepeatedGames_en

open RepeatedGames_en
open scoped Topology
open Filter


/-- Individual rationality: a payoff vector `u` is individually rational if
    each coordinate exceeds the player's minmax payoff (the worst a player
    can be forced to by the others). For a 2-player PD this is just `g.P`
    (the row player can be made to earn `P` if the column always defects).
    Type-forced via `≥ g.P` (no cited constants). -/
def IndividuallyRational (g : PrisonersDilemma) (u_row u_col : ℝ) : Prop :=
  u_row ≥ g.P ∧ u_col ≥ g.P

/-- Feasibility: a payoff vector is achievable as the expected payoff of
    some distribution over joint actions. In a 2x2 PD the feasible set is the
    convex hull of the four payoff profiles `(R, R), (S, T), (T, S), (P, P)`,
    characterized by non-negative weights summing to one. Type-forced: the
    formulas `g.R`, `g.S`, `g.T`, `g.P` are projections of the `PrisonersDilemma`
    structure, not external numerical data. -/
def Feasible (g : PrisonersDilemma) (u_row u_col : ℝ) : Prop :=
  ∃ pCC pCD pDC pDD : ℝ,  -- probability weights summing to 1
    pCC + pCD + pDC + pDD = 1 ∧
    pCC ≥ 0 ∧ pCD ≥ 0 ∧ pDC ≥ 0 ∧ pDD ≥ 0 ∧
    u_row = pCC * g.R + pCD * g.S + pDC * g.T + pDD * g.P ∧
    u_col = pCC * g.R + pCD * g.T + pDC * g.S + pDD * g.P

/-- Convexity of the feasible set (#14990): any convex combination of two
    feasible payoff vectors is feasible. First brick of the Folk theorem —
    the Fudenberg–Maskin construction interpolates between the target joint
    action and a punishment phase, so it requires the set of realizable
    payoffs to be stable under barycentres. Direct proof on the `Feasible`
    existential (no Mathlib `convexHull`): the witness weights combine as
    `lam * p + (1 - lam) * q`, which stays non-negative (product of
    non-negatives) and sums to one (affine combination of the two unit
    sums). -/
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

/-- Discounted payoff of the reference (row) player under a trajectory of
    joint actions `a` and discount factor `δ`. Generalizes `coopValue` /
    `deviateValue` (stationary special cases) to an arbitrary trajectory:
    `Σ' n, δⁿ · stagePayoff g (a n).1 (a n).2`. The column player's payoff
    under the same trajectory is obtained by swapping the joint-action
    components (see `folk_theorem_discounted`). -/
noncomputable def discountedPayoff (g : PrisonersDilemma) (δ : ℝ)
    (a : ℕ → PDAction × PDAction) : ℝ :=
  ∑' n : ℕ, δ^n * stagePayoff g (a n).1 (a n).2

/-- Euclidean division equivalence: `n` splits into quotient and remainder,
    viewed as `ℕ ≃ Σ _ : Fin T, ℕ` (the fibre index is the remainder `n % T`,
    the inner index the quotient `n / T`). Hinge of the reordering of summation
    in the periodic Abel lemma: the unconditional series over `ℕ` is re-read
    fibre by fibre over the residues modulo `T`. -/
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
/-- **Periodic Abel lemma -- closed form** (the "delta to 1" brick of the
    Folk theorem, thread #15655): for a periodic trajectory of period `T` and a
    discount factor `δ` in `(0, 1)`, the NORMALIZED discounted payoff
    `(1 - δ) * discountedPayoff` is the quotient of the period block by the
    finite geometric sum of the denominator. The block decomposition
    `n = q * T + r` brings out the geometric series of ratio `δ ^ T` over the
    blocks and the intra-block factor `δ ^ r`: the discrete Abel theorem, the
    "average" leg of the verbal Fudenberg-Maskin theorem. Proof: the series
    over `ℕ` is transported along the Euclidean-division equivalence onto
    `Σ _ : Fin T, ℕ`, where each fibre (fixed remainder, increasing quotient)
    is a geometric series of ratio `δ ^ T` times the stage of the remainder;
    the aggregate over the `T` remainders is a finite sum. -/
theorem discountedPayoff_periodic_eq (g : PrisonersDilemma) {T : ℕ} (hT : 0 < T)
    (a : ℕ → PDAction × PDAction) (ha : ∀ n, a (n + T) = a n)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    (1 - δ) * discountedPayoff g δ a =
      (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
        ∑ i ∈ Finset.range T, δ ^ i := by
  -- (A) stage periodicity generalized to multiples of T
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
  -- (B) geometric series of ratio delta and delta ^ T
  have h0T : 0 ≤ δ ^ T := pow_nonneg (le_of_lt h0) T
  have h1T : δ ^ T < 1 := pow_lt_one₀ (le_of_lt h0) h1 hT.ne'
  have hgeoT : HasSum (fun m : ℕ => (δ ^ T) ^ m) ((1 - δ ^ T)⁻¹) :=
    hasSum_geometric_of_lt_one h0T h1T
  have hgeoδ : HasSum (fun n : ℕ => δ ^ n) ((1 - δ)⁻¹) :=
    hasSum_geometric_of_lt_one (le_of_lt h0) h1
  -- (C) stage bound: stagePayoff takes only four values
  have hC : ∀ n : ℕ,
      |stagePayoff g (a n).1 (a n).2| ≤ |g.R| + |g.S| + |g.T| + |g.P| := by
    intro n
    rcases a n with ⟨x, y⟩
    cases x <;> cases y <;> simp only [stagePayoff] <;>
      linarith [abs_nonneg g.R, abs_nonneg g.S, abs_nonneg g.T, abs_nonneg g.P]
  -- (D) summability of the whole series, by geometric comparison
  have hsumS : Summable (fun n : ℕ => δ ^ n * stagePayoff g (a n).1 (a n).2) := by
    refine Summable.of_norm_bounded
      ⟨(1 - δ)⁻¹ * (|g.R| + |g.S| + |g.T| + |g.P|),
        HasSum.mul_right (|g.R| + |g.S| + |g.T| + |g.P|) hgeoδ⟩ ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos h0 n)]
    exact mul_le_mul_of_nonneg_left (hC n) (pow_nonneg (le_of_lt h0) n)
  -- (E) transport from the sigma type to ℕ: the fibre of remainder r is geometric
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
  -- (F) fibres: for each remainder r, a geometric series of ratio delta ^ T
  have hfiber : ∀ r : Fin T, HasSum (fun b : ℕ =>
        (δ ^ T) ^ b * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
      ((1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2)) :=
    fun r => HasSum.mul_right _ hgeoT
  -- (G) aggregate over the T remainders (finite sum over Fin T)
  have hg : HasSum (fun r : Fin T =>
        (1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
      ((1 - δ ^ T)⁻¹ *
        ∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2) := by
    have hg1 := hasSum_fintype (fun r : Fin T =>
      (1 - δ ^ T)⁻¹ * (δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2))
    rw [Finset.mul_sum]
    exact hg1
  -- (H) summability over the sigma type, by transport of (D)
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
  -- (I) fibre-wise summation theorem (discrete Abel)
  have hsigma : HasSum (fun p : Σ _ : Fin T, ℕ =>
        (δ ^ T) ^ (p.2) *
          (δ ^ ((p.1 : ℕ)) * stagePayoff g (a (p.1 : ℕ)).1 (a (p.1 : ℕ)).2))
      ((1 - δ ^ T)⁻¹ *
        ∑ r : Fin T, δ ^ (r : ℕ) * stagePayoff g (a r).1 (a r).2) :=
    HasSum.sigma_of_hasSum hg hfiber hsumF
  -- (J) final transport to ℕ and identification of the tsum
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
  -- (K) finite geometric sum of the denominator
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
/-- **Periodic Abel lemma -- convergence to the time average** (the "delta to 1"
    brick of the Folk theorem, thread #15655): as the discount factor tends to 1
    from below, the normalized discounted payoff of a periodic trajectory
    converges to the arithmetic mean of the stages over one period. This is the
    quantitative reading of the limit passage in the Folk theorem: equilibria
    sustained by periodic trajectories reach exactly their time average. -/
theorem discountedPayoff_periodic_tendsto_timeAverage (g : PrisonersDilemma)
    {T : ℕ} (hT : 0 < T) (a : ℕ → PDAction × PDAction) (ha : ∀ n, a (n + T) = a n) :
    Filter.Tendsto (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, stagePayoff g (a n).1 (a n).2) / T)) := by
  -- polynomial continuity of the denominator and the numerator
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
  -- limit of the quotient (continuity of division, non-zero denominator at 1)
  have hquot : Filter.Tendsto (fun δ : ℝ =>
        (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, δ ^ i)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, (1:ℝ) ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, (1:ℝ) ^ i)) :=
    ((hNaux T).div (hDaux T) hDne).mono_left nhdsWithin_le_nhds
  -- on this filter, delta lies in (0, 1): the closed form applies
  have heq : (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      =ᶠ[nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1}]
      (fun δ : ℝ =>
        (∑ n ∈ Finset.range T, δ ^ n * stagePayoff g (a n).1 (a n).2) /
          ∑ i ∈ Finset.range T, δ ^ i) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact discountedPayoff_periodic_eq g hT a ha hδ.1 hδ.2
  -- transport of the quotient limit back to the original function
  have hfinal : Filter.Tendsto (fun δ : ℝ => (1 - δ) * discountedPayoff g δ a)
      (nhdsWithin (1:ℝ) {δ : ℝ | 0 < δ ∧ δ < 1})
      (nhds ((∑ n ∈ Finset.range T, (1:ℝ) ^ n * stagePayoff g (a n).1 (a n).2) / T)) := by
    have h := (tendsto_congr' heq).mpr hquot
    rwa [hD1] at h
  simpa only [one_pow, one_mul] using hfinal
/-- Refutation witness (#15655): the PD `T = 3, R = 2, P = 1, S = 0` — the
positional reading of `(3, 2, 1, 0)` in field order `(T, R, P, S)`. The four
`PrisonersDilemma` axioms hold by `norm_num` (no numerical data cited
downstream: everything is carried by the structure). This game carries the
feasible strictly-IR target `u = (2, 2)` (the cooperative vertex `(R, R)`),
which refutes the unnormalized statement of the discounted Folk theorem —
see `folk_theorem_discounted_unnormalized_refuted`. -/
def folkCounterexample : PrisonersDilemma where
  T := 3
  R := 2
  P := 1
  S := 0
  hTR := by norm_num
  hRP := by norm_num
  hPS := by norm_num
  hPD := by norm_num

/-- The Folk-theorem hypotheses ARE satisfied by the witness: for
`folkCounterexample` (T3, R2, P1, S0), the target `u = (2, 2)` is
individually rational, feasible (the cooperative vertex `(R, R)`: weights
`pCC = 1`, others zero) and strictly individually rational (`2 > P`). The
refutation below thus hits the statement itself, not a hypothesis artefact. -/
theorem folkCounterexample_hypotheses :
    IndividuallyRational folkCounterexample 2 2 ∧
      Feasible folkCounterexample 2 2 ∧
      (2 > folkCounterexample.P ∧ 2 > folkCounterexample.P) := by
  refine ⟨⟨?_, ?_⟩, ⟨1, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [folkCounterexample]

/-- Symmetrized stage-payoff sum on the witness game: any pair of moves earns
at least `2` in total. The four possible cases give `R + R = 4` (cooperation),
`S + T = 3` and `T + S = 3` (exploitation), `P + P = 2` (mutual defection) —
the minimum is the defection level. -/
lemma stage_sum_ge_two (x y : PDAction) :
    2 ≤ stagePayoff folkCounterexample x y + stagePayoff folkCounterexample y x := by
  cases x <;> cases y <;> simp only [stagePayoff, folkCounterexample] <;> norm_num

/-- **Refutation of the UNNORMALIZED statement** (#15655). The old conclusion
of the discounted Folk theorem — `discountedPayoff g d a = u_row ∧ … = u_col`
on the RAW series — is FALSE, for any threshold `δ_star < 1`: on the witness
game `folkCounterexample` (T3, R2, P1, S0) with the feasible strictly-IR
target `u = (2, 2)`, no trajectory can realize the pair `(2, 2)` once
`d > 1/2`.

    Argument (by contradiction): every stage profile earns at least `2` in
    total (`stage_sum_ge_two`), so the sum of the two series equals
    `Σ' dⁿ · (p_row + p_col) ≥ 2 · Σ' dⁿ = 2 / (1 - d)`. If both discounted
    payoffs were `2` each, the sum would be `4` — yet `2 / (1 - d) > 4`
    whenever `d > 1/2`. For any `δ_star < 1` pick `d = max δ_star (3/4)`
    (which satisfies `δ_star ≤ d < 1` and `d > 1/2`) and the contradiction
    fires.

    Technical detail: each series is summable because its sum is `2 ≠ 0`
    (`tsum_eq_zero_of_not_summable`), enabling `Summable.tsum_add` then the
    `Summable.tsum_le_tsum` comparison with the geometric series (doubled as
    `dⁿ + dⁿ` to stay within the basic infinite-sum lemmas). The repaired
    statement `folk_theorem_discounted` normalizes both equations by
    `1 - d`: the target is the discounted MEAN payoff, whose sum is
    `u_row + u_col`, compatible with the lower bound `2`. -/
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

/-! ## Greedy weight construction (proof of `folk_theorem_discounted`)

At a fixed discount factor `d`, we look for a trajectory whose discounted mean
payoff `(1 - d) * ∑' k, d ^ k * f (a k)` is exactly `∑ i, w₀ i * f i` for every
payoff function `f` on the four vertices, where `w₀` is the feasibility
distribution. The idea: deal `w₀` out step by step. We start from
`weightSeq d w₀ 0 = w₀` and, at each step, `(1 - d)` is taken from the index of
largest residual weight (`pickMax`) before renormalizing by `d`. Below, `w n i`
abbreviates `weightSeq d w₀ n i`:

    weightSeq d w₀ (n + 1) i = (w n i - (1 - d) * [i = pickMax (w n)]) / d.

Three facts carry the proof: the residual weights sum to `1` at every step
(`weightSeq_sum`); for `d ≥ 3/4` the weights stay non-negative
(`weightSeq_nonneg`: the largest weight is at least `1/4`, and the amount taken
`1 - d` at most `1/4`); the residual term `d ^ n * ∑ i, w n i * f i` tends to
`0` (`residual_tendsto_zero`). The trajectory `n ↦ actionOf (pickMax (w n))`
then has exactly `w₀` as its discounted visit distribution (`limit_identity`,
applied to the indicator functions of the vertices).

This is a balanced-word argument (greedy scheduling), with no polytope
topology: it builds a trajectory that realizes the target, not an equilibrium.
-/

/-- Index of a maximal weight of `w`: a single index, chosen once and for all. -/
private noncomputable def pickMax (w : Fin 4 → ℝ) : Fin 4 :=
  Classical.choose (Finset.exists_max_image Finset.univ w Finset.univ_nonempty)

private theorem pickMax_spec (w : Fin 4 → ℝ) : ∀ i : Fin 4, w i ≤ w (pickMax w) := by
  intro i
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ w Finset.univ_nonempty)).2 i
    (Finset.mem_univ i)

/-- Residual weights after `n` steps: at each step, `(1 - d)` is taken from the index of maximal weight, then the weights are renormalized by `d`. -/
private noncomputable def weightSeq (d : ℝ) (w₀ : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => w₀
  | n + 1 => fun i =>
      (weightSeq d w₀ n i - (1 - d) * (if i = pickMax (weightSeq d w₀ n) then 1 else 0)) / d

private theorem weightSeq_zero (d : ℝ) (w₀ : Fin 4 → ℝ) : weightSeq d w₀ 0 = w₀ := rfl

private theorem weightSeq_succ (d : ℝ) (w₀ : Fin 4 → ℝ) (n : ℕ) (i : Fin 4) :
    weightSeq d w₀ (n + 1) i =
      (weightSeq d w₀ n i - (1 - d) *
        (if i = pickMax (weightSeq d w₀ n) then 1 else 0)) / d := rfl

/-- Sum invariant: the residual weights total `1` at every step. -/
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
/-- Sign invariant: for `3/4 ≤ d < 1`, the residual weights stay non-negative — the maximal weight is at least `1/4`, and the amount taken `1 - d` at most `1/4`. -/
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

/-- One step of the recursion, read the other way round: `w n i = (1 - d) * [i = pickMax (w n)] + d * w (n + 1) i`. -/
private theorem residual_identity (d : ℝ) (w₀ : Fin 4 → ℝ) (hd : d ≠ 0) :
    ∀ n i, weightSeq d w₀ n i
        = (1 - d) * (if i = pickMax (weightSeq d w₀ n) then 1 else 0)
          + d * weightSeq d w₀ (n + 1) i := by
  intro n i
  rw [weightSeq_succ]
  field_simp
  ring

/-- The initial weight is the discounted sum of the amounts already taken, plus the residual `d ^ n * w n`. -/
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

/-- Joint action corresponding to vertex `i : Fin 4` (order: CC, CD, DC, DD). -/
private def actionOf : Fin 4 → PDAction × PDAction
  | ⟨0, _⟩ => (PDAction.cooperate, PDAction.cooperate)
  | ⟨1, _⟩ => (PDAction.cooperate, PDAction.defect)
  | ⟨2, _⟩ => (PDAction.defect, PDAction.cooperate)
  | _ => (PDAction.defect, PDAction.defect)

/-- Stage payoff of the row player on vertex `i`. -/
private def payoffRowOf (g : PrisonersDilemma) (i : Fin 4) : ℝ :=
  stagePayoff g (actionOf i).1 (actionOf i).2
/-- Stage payoff of the column player on vertex `i`. -/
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

/-- Finite payoff identity for an arbitrary payoff `f : Fin 4 → ℝ`. -/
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

/-- The residual is bounded: the weights are non-negative and sum to 1. -/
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
/-- Summability: each payoff of the trajectory is bounded by `d ^ k * ∑ i, |f i|`. -/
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

/-- The residual term `d ^ n * ∑ i, w n i * f i` tends to `0`. -/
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

/-- Limit identity: for every payoff function `f` on the vertices, the discounted mean payoff of the trajectory `n ↦ pickMax (weightSeq d w₀ n)` is exactly `∑ i, w₀ i * f i`. -/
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


/-- The DISCOUNTED Folk theorem (Fudenberg–Maskin 1986, simplified for 2x2),

    NORMALIZED form (#15655):

      For every strictly individually rational feasible payoff
      `u = (u_row, u_col)`, there exists δ* < 1 such that for all δ ∈ [δ*, 1) the
      vector `u` is realized as the discounted MEAN payoff of a trajectory of
      joint actions — each equation carries the `1 - d` factor:
      `(1 - d) · Σ' dⁿ · payoff = u`.

    The normalization is not cosmetic: the RAW statement
    (`discountedPayoff … = u` without the factor) is formally refuted by
    `folk_theorem_discounted_unnormalized_refuted` above — on the witness
    game (T3, R2, P1, S0) with the feasible strictly-IR target (2, 2), the
    sum of the two series is bounded below by `2 / (1 - d) > 4` whenever
    `d > 1/2`, so no trajectory can realize the raw pair near 1. The MEAN
    payoff escapes the refutation: its sum is `u_row + u_col`, within the
    range allowed by the lower bound.

    The conclusion is a **real equation** (`(1 - d) * discountedPayoff … =
    u_row ∧ … = u_col`), not `True`: for every δ ∈ [δ*, 1), it asks for a
    trajectory whose discounted mean payoff realizes the target vector
    EXACTLY. Do NOT close on `True`: with a trivial conclusion, an empty proof
    would yield a "−1" with no mathematics (lesson #10188).

    Proof (closure #1453, 2026-12-30): greedy weight construction, described
    in the section of the same name. The feasibility weights
    `w₀ = (pCC, pCD, pDC, pDD)` are dealt out step by step (`weightSeq`): at
    each step `(1 - d)` is taken from the largest residual weight
    (`pickMax`), then the weights are renormalized by `d`. For `d ≥ 3/4` the
    amount taken never exceeds the largest weight (which is at least `1/4`),
    so the weights stay non-negative; `limit_identity` then says that the
    trajectory playing the chosen vertex has discounted mean payoff
    `∑ i, w₀ i * f i`, for every payoff function `f` on the four vertices.
    Hence `δ* = 3/4`, for the row player (`f = payoffRowOf`) as for the
    column player (`f = payoffColOf`).

    Two limits of the statement, to be read before citing the theorem. It asks
    for a **trajectory**, not a strategy profile: resistance to unilateral
    deviation (sustainment as SPNE) remains the full Fudenberg–Maskin wall,
    out of scope of this grain (see `grim_trigger_sustains_iff` for the
    grim-trigger special case, proven). And the proof uses neither
    `IndividuallyRational` nor the "strict IR" hypothesis, which serve to
    place the target in the equilibrium version of the theorem. -/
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
  -- Normalized statement (2026-09-13, #15655): the `1 - d` factor sits on
  -- BOTH equations — this is the discounted MEAN payoff, the standard
  -- Fudenberg–Maskin conclusion. The old unnormalized conclusion was FALSE:
  -- formally refuted by `folk_theorem_discounted_unnormalized_refuted`
  -- (witness T3/R2/P1/S0, u = (2, 2): every stage earns at least 2 in total,
  -- so the sum of the two series is ≥ 2 / (1 - d) > 4 = u_row + u_col once
  -- d > 1/2 — no trajectory realizes the raw pair near 1).
  --
  -- Proof (closure #1453): greedy weight construction, section
  -- "Greedy weight construction" above. The feasibility weights
  -- w₀ = (pCC, pCD, pDC, pDD) are dealt out step by step by `weightSeq`: at
  -- each step (1 - d) is taken from the largest residual weight
  -- (`pickMax`), then the weights are renormalized by d. For d ≥ 3/4 the
  -- amount taken never exceeds the largest weight (at least 1/4), so the
  -- weights stay non-negative, and `limit_identity` gives the discounted
  -- mean payoff of the played trajectory: ∑ i, w₀ i * f i, for every payoff
  -- function f. Hence δ* = 3/4, applied to `payoffRowOf` (row) and
  -- `payoffColOf` (column).
  --
  -- Statement edge repaired (2026-08-15): the old quantifier "∀ d ≥ δ*"
  -- (no d < 1 bound) made the theorem FALSE — at d ≥ 1 the series
  -- ∑' d^n · payoff diverge and `tsum` is 0 (junk value), so no
  -- u ≠ 0 is realizable (witness: g = ⟨3, 2, 1, 0⟩, u = (2, 2), d = 2).
  -- The "d < 1" bound repairs without strengthening: the prover picks δ* ≥ 0,
  -- hence d ∈ [δ*, 1) ⊆ [0, 1) and the series converge absolutely.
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

/-- Boundary case δ = 0: with no weight on the future, the discounted values
    collapse to the stage payoffs — the repeated game reduces to the one-shot
    game. This is the Folk theorem's boundary case (the only one-shot Nash
    equilibrium is (Defect, Defect) with payoff (P, P)) and anchors the
    construction. Proven: closed forms of `coopValue` / `deviateValue` at
    δ = 0 (`coopValue R 0 = R / (1 − 0) = R`, `deviateValue T P 0 = T + 0 = T`). -/
theorem folk_theorem_boundary (g : PrisonersDilemma) :
    coopValue g.R 0 = g.R ∧ coopValue g.P 0 = g.P ∧ deviateValue g.T g.P 0 = g.T := by
  simp [coopValue, deviateValue]

end RepeatedGames_en
