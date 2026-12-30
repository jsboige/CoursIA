import Gittins.Basic_en
import Gittins.Discount_en

/-!
# Gittins Index Theorem — structural facts and optimality

This file formalizes the Gittins index for multi-armed bandits with geometric
discounting, split into two layers:

* **Structural facts (known-mean model).** `BanditArm` carries only the
  true mean — no posterior distribution — so the model it represents is the
  *known-arm* setting. There the Gittins index equals the true mean (the
  retirement value at which playing vs. retiring is indifferent under geometric
  discounting): `gittins_index_known_arm` holds definitionally and
  `gittins_index_monotone_discount` holds because the index is `γ`-independent
  for a known arm — the classical `γ`-dependence lives in the *exploration* term,
  which is absent here (see `discount_monotone` in `Discount.lean` for the
  `γ`-dependence of the discounted value on the `ℝ` side).

* **Optimality (proved, known-mean model).** `gittins_optimality` is proved for
  the setting the type represents: `discountedValue` is a discounted sum without
  expectation, and the index policy picks an arm of maximal mean at each step
  (`policyMeanAt_gittins`). Every term of the series of any other policy is then
  bounded by `γⁿ · bestMean` (`policyMeanAt_le`), and `tsum_mono` concludes. The
  general setting with *uncertain* arms (exploration term, optimal stopping,
  Bellman) remains outside this lake: no statement here promises it.
-/

namespace Gittins_en

/-!
## Gittins Index Definition

The Gittins index of an arm is the supremum of "retirement values"
such that continuing to play the arm is better than retiring with that value.
-/

/-- The Gittins index of a bandit arm.

    In the **known-mean model** that `BanditArm` represents (an arm carrying only
    its true mean — no posterior uncertainty), the Gittins index equals the true
    mean. It is the retirement value `λ` at which playing the arm forever
    (`μ · Σ γⁿ = μ / (1 - γ)`, see `present_value_constant` in `Discount.lean`)
    is indifferent to retiring at `λ` (`λ / (1 - γ)`), i.e. `λ = μ`.

    The `γ`-dependence and the non-triviality of the classical Gittins index live
    entirely in the *exploration* term, which requires an uncertain posterior
    (e.g. Beta–Bernoulli) and the optimal-stopping / Bellman machinery that is
    absent from Mathlib. That term is absent here; `gittins_optimality` below is
    proved for the known-mean model. -/
def gittinsIndex (arm : BanditArm) (γ : ℝ) (history : RewardHistory) : ℝ :=
  arm.trueMean

/-!
## Optimality Theorem

The Gittins index policy (play the arm with highest Gittins index)
is optimal for the discounted infinite-horizon multi-armed bandit,
in the known-mean regime this lake formalizes.
-/

/-- A Gittins index policy: at each step, play the arm with highest Gittins index. -/
noncomputable def gittinsPolicy (inst : BanditInstance) (histories : Array RewardHistory) : Nat :=
  -- Argmax of the Gittins index over the arms (in the known-mean model this is
  -- the highest-`trueMean` arm, i.e. the greedy arm — correct for known arms).
  ((Array.range inst.arms.size).foldl
    (fun (best : Nat × ℝ) i =>
      match inst.arms[i]? with
      | none => best
      | some arm =>
        let g := gittinsIndex arm inst.discount (histories[i]?.getD [])
        if g > best.2 then (i, g) else best)
    (0, 0)).1

/-- The mean reward of the arm that policy `π` plays at step `n`, and `0` when
    that index names no arm of the instance.

    This is the only reward this model can name: `BanditArm` carries only
    `trueMean`, so there is here neither a distribution to sample nor an
    expectation to take. -/
noncomputable def policyMeanAt (inst : BanditInstance) (π : Policy) (n : ℕ) : ℝ :=
  match inst.arms[π n]? with
  | some arm => arm.trueMean
  | none => 0

/-- **Discounted value of a policy** in the known-mean model:
    `V π = Σₙ γⁿ · μ(π n)`.

    This is a `tsum` over `ℝ` and **not an expectation**: the setting `BanditArm`
    represents is that of arms with known means, where each step's reward equals
    its true mean, with no randomness. Writing an `E[…]` here would misrepresent
    what the type carries; the probabilistic version (Beta–Bernoulli posterior,
    exploration term) is outside this lake — it is not this definition, which is
    precisely why the statement below is restricted to this setting instead of
    promising the general theorem.

    Under `0 < γ < 1` and bounded means the series converges;
    `present_value_constant` is the constant-reward case. -/
noncomputable def discountedValue (inst : BanditInstance) (π : Policy) : ℝ :=
  ∑' n : ℕ, inst.discount ^ n * policyMeanAt inst π n

/-!
## Supporting lemmas for the optimality proof

The index policy picks an arm of maximal mean at each step. These definitions
and lemmas name that maximum (`bestMean`) and establish that the argmax fold of
`gittinsPolicy` reaches it.
-/

/-- Mean read at an index: that of the designated arm, `0` if the index names no arm. -/
noncomputable def meanOpt (inst : BanditInstance) (i : Nat) : ℝ :=
  (inst.arms[i]?).map BanditArm.trueMean |>.getD 0

/-- Maximum of the means, floor `0`. -/
noncomputable def bestMean (inst : BanditInstance) : ℝ :=
  (List.range inst.arms.size).foldr (fun i acc => max (meanOpt inst i) acc) 0

/-- One step of the argmax fold of `gittinsPolicy`. -/
noncomputable def gstep (inst : BanditInstance) (best : Nat × ℝ) (i : Nat) : Nat × ℝ :=
  match inst.arms[i]? with
  | none => best
  | some arm =>
    if gittinsIndex arm inst.discount [] > best.2 then (i, gittinsIndex arm inst.discount [])
    else best

theorem policyMeanAt_eq (inst : BanditInstance) (π : Policy) (n : ℕ) :
    policyMeanAt inst π n = meanOpt inst (π n) := by
  cases h : inst.arms[π n]? with
  | none => simp only [policyMeanAt, meanOpt, h]; rfl
  | some arm => simp only [policyMeanAt, meanOpt, h]; rfl

theorem meanOpt_eq_of_get {inst : BanditInstance} {i : Nat} {arm : BanditArm}
    (h : inst.arms[i]? = some arm) : meanOpt inst i = arm.trueMean := by
  simp [meanOpt, h]

theorem meanOpt_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (i : Nat) : 0 ≤ meanOpt inst i := by
  cases h : inst.arms[i]? with
  | none => simp [meanOpt, h]
  | some arm =>
    rw [meanOpt_eq_of_get h]
    exact hmean arm (Array.mem_of_getElem? h)

theorem bestMean_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) : 0 ≤ bestMean inst := by
  show 0 ≤ (List.range inst.arms.size).foldr (fun i acc => max (meanOpt inst i) acc) 0
  induction (List.range inst.arms.size) with
  | nil => exact le_refl 0
  | cons i l ih => exact le_sup_of_le_right ih

theorem le_foldr_of_mem {inst : BanditInstance} {l : List Nat} {i : Nat} (hi : i ∈ l) :
    meanOpt inst i ≤ l.foldr (fun j acc => max (meanOpt inst j) acc) 0 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst h
      exact le_sup_left
    · exact le_trans (ih h) le_sup_right

/-- Every index stays below the maximum of the means (outside the arms, the read mean is `0`). -/
theorem meanOpt_le_best (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (k : Nat) :
    meanOpt inst k ≤ bestMean inst := by
  by_cases hk : k < inst.arms.size
  · exact le_foldr_of_mem (List.mem_range.mpr hk)
  · have hnone : inst.arms[k]? = none := Array.getElem?_eq_none (by omega)
    simp [meanOpt, hnone, bestMean_nonneg inst hmean]

theorem gittinsPolicy_eq (inst : BanditInstance) (histories : Array RewardHistory) :
    gittinsPolicy inst histories =
      ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1 := by
  unfold gittinsPolicy
  rw [← Array.foldl_toList, Array.toList_range]
  rfl

theorem gstep_some (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (arm : BanditArm)
    (heq : inst.arms[i]? = some arm) :
    gstep inst s i = s ∨ gstep inst s i = (i, arm.trueMean) := by
  simp only [gstep, heq]
  by_cases h : gittinsIndex arm inst.discount [] > s.2
  · rw [if_pos h]
    exact Or.inr rfl
  · rw [if_neg h]
    exact Or.inl rfl

theorem gstep_cases (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) :
    gstep inst s i = s ∨ gstep inst s i = (i, meanOpt inst i) := by
  cases h : inst.arms[i]? with
  | none => exact Or.inl (by simp only [gstep, h])
  | some arm =>
    rw [meanOpt_eq_of_get h]
    exact gstep_some inst s i arm h

theorem gstep_lt (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (h : gstep inst s i ≠ s) :
    s.2 < meanOpt inst i := by
  cases heq : inst.arms[i]? with
  | none => exact absurd (by simp only [gstep, heq] : gstep inst s i = s) h
  | some arm =>
    rw [meanOpt_eq_of_get heq]
    by_cases hg : gittinsIndex arm inst.discount [] > s.2
    · simpa [gittinsIndex] using hg
    · exact absurd (by simp only [gstep, heq, if_neg hg] : gstep inst s i = s) h

theorem gstep_ne (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (hs : 0 ≤ s.2)
    (hlt : s.2 < meanOpt inst i) : gstep inst s i ≠ s := by
  cases heq : inst.arms[i]? with
  | none =>
    rw [meanOpt, heq] at hlt
    simp only [Option.map_none, Option.getD_none] at hlt
    exact absurd hlt (not_lt_of_ge hs)
  | some arm =>
    rw [meanOpt_eq_of_get heq] at hlt
    intro e
    have hg : gittinsIndex arm inst.discount [] > s.2 := by simpa [gittinsIndex] using hlt
    have hstep : gstep inst s i = (i, gittinsIndex arm inst.discount []) := by
      simp only [gstep, heq, if_pos hg]
    rw [hstep] at e
    have h2 := congrArg Prod.snd e
    simp only [gittinsIndex] at h2
    linarith

/-! ### Two generic properties of an argmax fold -/

/-- The final value of the fold is the maximum of the initial value and the values encountered. -/
theorem argmax_value {step : (Nat × ℝ) → Nat → (Nat × ℝ)} {f : Nat → ℝ}
    (H1 : ∀ s i, step s i = s ∨ step s i = (i, f i))
    (H2 : ∀ s i, step s i ≠ s → s.2 < f i)
    (H3 : ∀ s i, 0 ≤ s.2 → s.2 < f i → step s i ≠ s)
    (l : List Nat) (s : Nat × ℝ) (hs : 0 ≤ s.2) :
    (l.foldl step s).2 = max s.2 (l.foldr (fun i acc => max (f i) acc) 0) := by
  induction l generalizing s with
  | nil =>
    show s.2 = max s.2 0
    exact (sup_eq_left.mpr hs).symm
  | cons i l ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    have key : step s i = s ∨ (step s i ≠ s ∧ step s i = (i, f i)) := by
      rcases H1 s i with h | h
      · exact Or.inl h
      · by_cases hd : (i, f i) = s
        · exact Or.inl (h.trans hd)
        · exact Or.inr ⟨fun e => hd (h.symm.trans e), h⟩
    rcases key with h | ⟨hne, h⟩
    · have hfi : f i ≤ s.2 := by
        by_contra hfi
        exact (H3 s i hs (lt_of_not_ge hfi)) h
      rw [h, ← sup_assoc, sup_eq_left.mpr hfi]
      exact ih s hs
    · have hlt := H2 s i hne
      have hfi : 0 ≤ f i := le_trans hs (le_of_lt hlt)
      rw [h]
      simp only [ih (i, f i) hfi]
      exact (sup_eq_right.mpr (le_trans (le_of_lt hlt) le_sup_left)).symm

/-- The final value is carried by the final index. -/
theorem argmax_witness {step : (Nat × ℝ) → Nat → (Nat × ℝ)} {f : Nat → ℝ}
    (H1 : ∀ s i, step s i = s ∨ step s i = (i, f i))
    (l : List Nat) (s : Nat × ℝ) (hs : s.2 ≤ f s.1) :
    (l.foldl step s).2 ≤ f (l.foldl step s).1 := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    simp only [List.foldl_cons]
    rcases H1 s i with h | h
    · rw [h]
      exact ih s hs
    · rw [h]
      exact ih _ (le_refl (f i))

/-- The index policy reaches the maximum of the means, at each step. -/
theorem policyMeanAt_gittins (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean)
    (histories : Array RewardHistory) (n : ℕ) :
    policyMeanAt inst (fun _ => gittinsPolicy inst histories) n = bestMean inst := by
  have hA := argmax_value (step := gstep inst) (f := meanOpt inst) (gstep_cases inst) (gstep_lt inst)
    (gstep_ne inst) (List.range inst.arms.size) (0, 0) (le_refl 0)
  have hB := argmax_witness (step := gstep inst) (f := meanOpt inst) (gstep_cases inst)
    (List.range inst.arms.size) (0, 0) (meanOpt_nonneg inst hmean 0)
  have hval : ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).2 = bestMean inst := by
    rw [hA]
    exact sup_eq_right.mpr (bestMean_nonneg inst hmean)
  have h1 : policyMeanAt inst (fun _ => gittinsPolicy inst histories) n =
      policyMeanAt inst (fun _ => ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1) n :=
    congrArg (fun k : Nat => policyMeanAt inst (fun _ => k) n) (gittinsPolicy_eq inst histories)
  have h2 : policyMeanAt inst (fun _ => ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1) n =
      meanOpt inst ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1 :=
    policyMeanAt_eq inst _ n
  exact h1.trans (h2.trans
    (le_antisymm (meanOpt_le_best inst hmean _) (hval.symm.trans_le hB)))

/-- Every policy stays below the maximum of the means, at each step. -/
theorem policyMeanAt_le (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (π : Policy) (n : ℕ) :
    policyMeanAt inst π n ≤ bestMean inst := by
  rw [policyMeanAt_eq]
  exact meanOpt_le_best inst hmean _

theorem policyMeanAt_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (π : Policy) (n : ℕ) :
    0 ≤ policyMeanAt inst π n := by
  rw [policyMeanAt_eq]
  exact meanOpt_nonneg inst hmean _

/-- **Gittins Index Theorem, in the setting this lake formalizes**
    (Gittins 1979, Weber 1992 for the general statement): with known means, the
    Gittins index policy maximizes the discounted value `discountedValue` over
    all policies.

    **What this statement does not say, and does not claim to say.** The Gittins
    theorem concerns *uncertain* arms, where the index arbitrates exploration
    against exploitation — that is where it differs from the greedy policy. Here
    `gittinsIndex` equals `trueMean` (`gittins_index_known_arm`) and the index
    policy **coincides** with the greedy one (`gittinsPolicy_eq_greedyPolicy`), so
    the statement is the optimality of the greedy policy under known means, and it
    is true as such. The uncertain setting — hence the theorem in its real scope —
    remains outside this lake. Writing the converse (passing this case off as the
    general theorem) would be exactly the degradation this file refuses.

    **Proof.** The index policy picks an arm of maximal mean at each step
    (`policyMeanAt_gittins`): the index equals `trueMean`, so the argmax fold of
    `gittinsPolicy` reaches `bestMean` (generic lemmas `argmax_value` and
    `argmax_witness` applied to the fold `gstep`). Every term `γⁿ · μ(π n)` of any
    policy is then bounded by `γⁿ · bestMean` (`policyMeanAt_le`) with non-negative
    terms (`policyMeanAt_nonneg`), the majorant series is summable
    (`summable_geometric_of_lt_one`), and `tsum_mono` concludes. -/
theorem gittins_optimality (inst : BanditInstance)
    (hγ_pos : 0 < inst.discount) (hγ_lt : inst.discount < 1)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) :
    ∀ π : Policy,
      discountedValue inst (fun _ => gittinsPolicy inst (Array.replicate inst.arms.size []))
        ≥ discountedValue inst π := by
  intro π
  have hg := policyMeanAt_gittins inst hmean (Array.replicate inst.arms.size [])
  have hpterm : ∀ n : ℕ,
      inst.discount ^ n * policyMeanAt inst π n ≤ inst.discount ^ n * bestMean inst :=
    fun n => mul_le_mul_of_nonneg_left (policyMeanAt_le inst hmean π n)
      (pow_nonneg (le_of_lt hγ_pos) n)
  have hgsum : Summable (fun n : ℕ => inst.discount ^ n * bestMean inst) :=
    Summable.mul_right _ (summable_geometric_of_lt_one (le_of_lt hγ_pos) hγ_lt)
  have hfsum : Summable (fun n : ℕ => inst.discount ^ n * policyMeanAt inst π n) :=
    hgsum.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (le_of_lt hγ_pos) n) (policyMeanAt_nonneg inst hmean π n))
      hpterm
  have hgt : (fun n : ℕ =>
      inst.discount ^ n *
        policyMeanAt inst (fun _ => gittinsPolicy inst (Array.replicate inst.arms.size [])) n) =
      (fun n : ℕ => inst.discount ^ n * bestMean inst) := by
    funext n
    rw [hg n]
  unfold discountedValue
  rw [hgt]
  exact hfsum.tsum_mono hgsum hpterm

/-!
## Structural Properties (proven, known-mean model)

These are the provable properties of the Gittins index in the known-mean model
that `BanditArm` represents. They hold definitionally / by reflexivity because
the index equals `trueMean`. Optimality in this model is proved above
(`gittins_optimality`); the uncertain regime remains outside this lake.
-/

/-- The Gittins index of a known arm (empty history — no posterior uncertainty)
    equals its true mean. Definitional in the known-mean model: the index is
    calibrated to the retirement value `μ`, independent of `history` and `γ`. -/
theorem gittins_index_known_arm (arm : BanditArm) (γ : ℝ) :
    gittinsIndex arm γ [] = arm.trueMean := by
  rfl

/-- The Gittins index is non-decreasing in the discount factor `γ`.

    In the known-mean model the index is `γ`-independent (it equals `trueMean`
    regardless of patience), so the inequality holds *with equality* — the
    `γ`-dependence of the classical index arises purely from the exploration
    value, absent for a known arm (`discount_monotone` in `Discount.lean` captures
    the `γ`-dependence of the *discounted value* on the `ℝ` side).

    **Proven (#4039 Barrier B closed).** After the `Float → ℝ` port of
    `BanditArm.trueMean` / `BanditInstance.discount`, the goal reduces to
    `arm.trueMean ≤ arm.trueMean` on `ℝ`, which holds by reflexivity (`le_refl`).
    The earlier `Float`-order wart (IEEE 754 `≤` not reflexive, no `Preorder Float`
    instance) is gone: a bandit mean is a real number, never `NaN`. -/
theorem gittins_index_monotone_discount (arm : BanditArm) (γ₁ γ₂ : ℝ)
    (h : γ₁ ≤ γ₂) :
    gittinsIndex arm γ₁ [] ≤ gittinsIndex arm γ₂ [] := by
  simp only [gittinsIndex]
  apply le_refl

/-- Greedy (myopic) policy: always play the arm with the highest true mean.
    This is the same argmax as `gittinsPolicy` but read directly off `arm.trueMean`
    rather than through the Gittins index. -/
noncomputable def greedyPolicy (inst : BanditInstance) : Nat :=
  ((Array.range inst.arms.size).foldl
    (fun (best : Nat × ℝ) i =>
      match inst.arms[i]? with
      | none => best
      | some arm =>
        let g := arm.trueMean
        if g > best.2 then (i, g) else best)
    (0, 0)).1

/-- In the known-mean model, the Gittins policy **coincides** with the greedy
    policy, regardless of the observed history: the Gittins index equals `trueMean`
    (`gittins_index_known_arm`), so both argmaxes range over the same quantity. The
    proof is definitional (reduction to the identity of the two folds after unfolding
    `gittinsIndex`).

    This is precisely why the former "Gittins beats greedy" statement was vacuous
    here: the dominance of the Gittins policy over the greedy approach only appears
    in the uncertain-belief regime (Beta–Bernoulli posterior, exploration), which
    requires the optimal-stopping / Bellman machinery absent from Mathlib — outside
    this lake. In the known-arm model, Gittins = greedy, full stop. -/
theorem gittinsPolicy_eq_greedyPolicy (inst : BanditInstance)
    (histories : Array RewardHistory) :
    gittinsPolicy inst histories = greedyPolicy inst := by
  unfold gittinsPolicy greedyPolicy gittinsIndex
  rfl

end Gittins_en
