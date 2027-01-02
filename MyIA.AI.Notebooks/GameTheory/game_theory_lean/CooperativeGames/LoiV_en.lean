/-
  CooperativeGames.LoiV — the first sentence of law V (EPIC #12204, tranche A19)
  =============================================================================

  Statement (A18, §6): every entry order gives the same gains if and only
  if the game is additive. Here "the gain of a player in an order" is their
  marginal contribution to the set of their predecessors; as all orders are
  scanned, that predecessor set ranges over every subset not containing the
  player. The equivalence is therefore proved at the coalition level
  (exchange lemma, then induction on the predecessor coalition), and carried
  to orders by `orderGain_eq_singleton`. The converse at order level is
  proved here as well (G11): invariance of the gains over all
  duplicate-free lists containing all players kills the second
  differences, by swapping two consecutive entries
  (`secondDiff_zero_of_orderGain_invariant`).

  What is proved here:
  - the exchange lemma: swapping two consecutive entries changes the gain
    of each of the two by the second difference, and does not change the
    predecessor coalition of the other players (their marginal gain is a
    function of that coalition alone);
  - the equivalence: all second differences vanish if and only if the game
    is additive (weights `w i = v {i}`);
  - G11: invariance of the gains over all complete orders (duplicate-free
    lists containing all players) is equivalent to additivity
    (`additive_iff_orderGain_invariant`);
  - a counterexample that compiles: `v {0} = v {1} = 1`, `v {0,1} = 3` —
    the order matters (player 0's marginal gain is 2 when entering after
    1, 1 when entering first — the values follow from the definition; the
    theorem states the difference, `≠`).

  Docstrings in French (lean-i18n rule); the `_en` twin is byte-identical
  except for comments.
-/

import CooperativeGames.Basic

open TUGame

namespace LoiV

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Second difference of the game `G` in `i`, `j` from the coalition `S`:
    what the entry of `j` before `i` adds to the marginal gain of `i` (and
    symmetrically). -/
def secondDiff (G : TUGame N) (i j : N) (S : Finset N) : ℝ :=
  G.v (insert i (insert j S)) - G.v (insert i S) - G.v (insert j S) + G.v S

/--   A game is additive if it is a sum of player weights:
    `v S = ∑ i ∈ S, w i` for some weight `w`. The convention `v ∅ = 0` is
    then automatic (empty sum). -/
def Additive (G : TUGame N) : Prop :=
  ∃ w : N → ℝ, ∀ S : Finset N, G.v S = ∑ i ∈ S, w i

theorem union_singleton_eq_insert (S : Finset N) (i : N) :
    S ∪ {i} = insert i S := by
  ext x
  simp

theorem marginalContribution_eq_insert (G : TUGame N) (i : N) (S : Finset N) :
    G.marginalContribution i S = G.v (insert i S) - G.v S := by
  unfold TUGame.marginalContribution
  rw [union_singleton_eq_insert]

theorem secondDiff_comm (G : TUGame N) (i j : N) (S : Finset N) :
    secondDiff G i j S = secondDiff G j i S := by
  unfold secondDiff
  rw [Finset.insert_comm i j S]
  ring

/--   Exchange lemma (first player): if `j` enters before `i`, the marginal
    gain of `i` increases by the second difference. -/
theorem exchange_i (G : TUGame N) {i j : N} {S : Finset N}
    (hji : j ≠ i) (hi : i ∉ S) (hj : j ∉ S) :
    G.marginalContribution i (insert j S) - G.marginalContribution i S
      = secondDiff G i j S := by
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold secondDiff
  ring

/--   Exchange lemma (second player): symmetrically, the second difference
    is the same for `j`. -/
theorem exchange_j (G : TUGame N) {i j : N} {S : Finset N}
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    G.marginalContribution j (insert i S) - G.marginalContribution j S
      = secondDiff G j i S := by
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold secondDiff
  ring

/--   If all second differences vanish, a player's marginal gain does not
    depend on the predecessor coalition: it equals `v {i}`. This is the
    content of "every order gives the same gains". -/
theorem marginal_eq_singleton_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0)
    (i : N) (S : Finset N) (hi : i ∉ S) :
    G.marginalContribution i S = G.v {i} := by
  revert hi
  induction S using Finset.induction_on generalizing i with
  | empty =>
      intro _
      rw [marginalContribution_eq_insert]
      simp [G.empty_zero]
  | @insert a S ha ih =>
      intro hi_insert
      have hiS : i ∉ S := fun hmem => hi_insert (Finset.mem_insert_of_mem hmem)
      have hai : a ≠ i := fun h => hi_insert (by simp [h])
      have hdiff := h i a S hai.symm hiS ha
      have hexch := exchange_i G (j := a) (S := S) hai hiS ha
      have hstep : G.marginalContribution i (insert a S) = G.marginalContribution i S := by
        have := hexch
        rw [hdiff] at this
        linarith
      rw [hstep, ih i hiS]

/--   An additive game has all its second differences vanishing. -/
theorem secondDiff_zero_of_additive (G : TUGame N) (hG : Additive G)
    {i j : N} {S : Finset N} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    secondDiff G i j S = 0 := by
  obtain ⟨w, hw⟩ := hG
  unfold secondDiff
  rw [hw, hw, hw, hw]
  have h1 : ∑ x ∈ insert i (insert j S), w x = w i + w j + ∑ x ∈ S, w x := by
    rw [Finset.sum_insert (by simp [hi, hj, hij]), Finset.sum_insert hj]
    ring
  have h2 : ∑ x ∈ insert i S, w x = w i + ∑ x ∈ S, w x := Finset.sum_insert hi
  have h3 : ∑ x ∈ insert j S, w x = w j + ∑ x ∈ S, w x := Finset.sum_insert hj
  rw [h1, h2, h3]
  ring

/--   If all second differences vanish, the game is additive, with weights
    `w i = v {i}`. -/
theorem additive_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) :
    Additive G := by
  refine ⟨fun i => G.v {i}, ?_⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp [G.empty_zero]
  | @insert a S ha ih =>
      have hstep : G.v (insert a S) = G.v {a} + G.v S := by
        have hm := marginal_eq_singleton_of_secondDiff_zero G h a S ha
        rw [marginalContribution_eq_insert] at hm
        linarith
      rw [hstep, ih, Finset.sum_insert ha]

/--   First sentence of law V: all second differences vanish if and only if
    the game is additive. -/
theorem secondDiff_zero_iff_additive (G : TUGame N) :
    (∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) ↔ Additive G :=
  ⟨additive_of_secondDiff_zero G, fun hG i j S hij hi hj =>
    secondDiff_zero_of_additive G hG hij hi hj⟩

/--   The predecessors of `i` in the order `π`: the elements preceding the
    first occurrence of `i`. -/
def predecessors (π : List N) (i : N) : Finset N :=
  (π.takeWhile (· ≠ i)).toFinset

theorem not_mem_predecessors (π : List N) (i : N) :
    i ∉ predecessors π i := by
  intro hmem
  rw [predecessors, List.mem_toFinset] at hmem
  simpa using List.mem_takeWhile_imp hmem

/--   The gain of `i` in the order `π`: their marginal contribution to the
    predecessors. -/
def orderGain (G : TUGame N) (π : List N) (i : N) : ℝ :=
  G.marginalContribution i (predecessors π i)

/--   Consequence for orders: if all second differences vanish, the gain of
    `i` equals `v {i}` in *every* order. -/
theorem orderGain_eq_singleton_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) (π : List N) (i : N) :
    orderGain G π i = G.v {i} :=
  marginal_eq_singleton_of_secondDiff_zero G h i _ (not_mem_predecessors π i)

/-- `takeWhile (· ≠ i)` on `l ++ i :: rest` yields `l` as soon as every
    element of `l` differs from `i`. -/
lemma takeWhile_append_cons_of_forall_ne (l : List N) (i : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ i) : (l ++ i :: rest).takeWhile (· ≠ i) = l := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a l ih =>
      have ha : a ≠ i := h a (by simp)
      have hl : ∀ x ∈ l, x ≠ i := fun x hx => h x (by simp [hx])
      rw [List.cons_append, List.takeWhile_cons, ih hl]
      simp [ha]

/-- Two consecutive heads: `takeWhile (· ≠ j)` on `l ++ i :: j :: rest`
    yields `l ++ [i]` as soon as every element of `l` differs from `j`
    and `i ≠ j`. -/
lemma takeWhile_append_cons_cons_of_forall_ne (l : List N) (i j : N)
    (rest : List N) (h : ∀ x ∈ l, x ≠ j) (hij : i ≠ j) :
    (l ++ i :: j :: rest).takeWhile (· ≠ j) = l ++ [i] := by
  induction l with
  | nil => simp [List.takeWhile, hij]
  | cons a l ih =>
      have ha : a ≠ j := h a (by simp)
      have hl : ∀ x ∈ l, x ≠ j := fun x hx => h x (by simp [hx])
      rw [List.cons_append, List.takeWhile_cons, ih hl]
      simp [ha]

/-- The predecessors of `i` in `l ++ i :: rest` are exactly `l`. -/
lemma predecessors_append_cons (l : List N) (i : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ i) : predecessors (l ++ i :: rest) i = l.toFinset := by
  unfold predecessors
  rw [takeWhile_append_cons_of_forall_ne l i rest h]

/-- The predecessors of `j` in `l ++ i :: j :: rest` are `l ++ [i]`. -/
lemma predecessors_append_cons_cons (l : List N) (i j : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ j) (hij : i ≠ j) :
    predecessors (l ++ i :: j :: rest) j = (l ++ [i]).toFinset := by
  unfold predecessors
  rw [takeWhile_append_cons_cons_of_forall_ne l i j rest h hij]

/-- Duplicate-free: `l ++ a :: b :: m` when the four blocks are pairwise
    disjoint elementwise and `l`, `m` are duplicate-free. -/
lemma nodup_append_two {l m : List N} {a b : N}
    (hl : l.Nodup) (hm : m.Nodup)
    (ha_l : ∀ x ∈ l, x ≠ a) (hb_l : ∀ x ∈ l, x ≠ b)
    (ha_m : ∀ x ∈ m, x ≠ a) (hb_m : ∀ x ∈ m, x ≠ b)
    (hlm : ∀ x ∈ l, ∀ y ∈ m, x ≠ y) (hab : a ≠ b) :
    (l ++ a :: b :: m).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hab, fun h => ha_m a h rfl⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => hb_m b h rfl, hm⟩
  · intro x hx y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact ha_l x hx
    · exact hb_l x hx
    · exact hlm x hx y hy

/-- Every element of `l`, `a`, `b` or `m` belongs to `l ++ a :: b :: m`. -/
lemma mem_append_two {l m : List N} {a b : N} {x : N}
    (h : x ∈ l ∨ x = a ∨ x = b ∨ x ∈ m) : x ∈ l ++ a :: b :: m := by
  rcases h with h | rfl | rfl | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (by simp)
  · exact List.mem_append_right _ (by simp)
  · exact List.mem_append_right _ (by simp [h])

/-- The players remaining after `S`, `i` and `j`: the players outside
    `insert j (insert i S)`. -/
def restAfter (S : Finset N) (i j : N) : Finset N :=
  Finset.univ \ insert j (insert i S)

lemma not_mem_restAfter_S {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ∉ S := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.2.2

lemma not_mem_restAfter_i {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ≠ i := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.2.1

lemma not_mem_restAfter_j {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ≠ j := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.1

lemma mem_restAfter_of_not_mem {S : Finset N} {i j : N} {x : N}
    (hxS : x ∉ S) (hxi : x ≠ i) (hxj : x ≠ j) : x ∈ restAfter S i j := by
  rw [restAfter, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ x, ?_⟩
  simp only [Finset.mem_insert, not_or]
  exact ⟨hxj, hxi, hxS⟩

/-- Both orders `S.toList ++ i :: j :: R.toList` and
    `S.toList ++ j :: i :: R.toList` are duplicate-free and contain
    all players, when `i ≠ j`, `i ∉ S`, `j ∉ S`. -/
lemma orders_valid (S : Finset N) {i j : N} (hij : i ≠ j) (hi : i ∉ S)
    (hj : j ∉ S) :
    (S.toList ++ i :: j :: (restAfter S i j).toList).Nodup ∧
    (S.toList ++ j :: i :: (restAfter S i j).toList).Nodup ∧
    (∀ x, x ∈ S.toList ++ i :: j :: (restAfter S i j).toList) ∧
    (∀ x, x ∈ S.toList ++ j :: i :: (restAfter S i j).toList) := by
  have hS_not_i : ∀ x ∈ S.toList, x ≠ i := by
    intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
  have hS_not_j : ∀ x ∈ S.toList, x ≠ j := by
    intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hj (h ▸ hx)
  have hR_not_i : ∀ x ∈ (restAfter S i j).toList, x ≠ i := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_i hx
  have hR_not_j : ∀ x ∈ (restAfter S i j).toList, x ≠ j := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_j hx
  have hR_not_S : ∀ x ∈ (restAfter S i j).toList, x ∉ S := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_S hx
  have hS_R : ∀ x ∈ S.toList, ∀ y ∈ (restAfter S i j).toList, x ≠ y := by
    intro x hx y hy hxy
    rw [Finset.mem_toList] at hx
    exact hR_not_S y hy (hxy ▸ hx)
  have hcover : ∀ x : N, x ∈ S ∨ x = i ∨ x = j ∨ x ∈ restAfter S i j := by
    intro x
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · by_cases hxi : x = i
      · exact Or.inr (Or.inl hxi)
      · by_cases hxj : x = j
        · exact Or.inr (Or.inr (Or.inl hxj))
        · exact Or.inr (Or.inr (Or.inr (mem_restAfter_of_not_mem hxS hxi hxj)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nodup_append_two (Finset.nodup_toList S) (Finset.nodup_toList _)
      hS_not_i hS_not_j hR_not_i hR_not_j hS_R hij
  · exact nodup_append_two (Finset.nodup_toList S) (Finset.nodup_toList _)
      hS_not_j hS_not_i hR_not_j hR_not_i hS_R hij.symm
  · intro x
    apply mem_append_two
    rcases hcover x with h | rfl | rfl | h
    · exact Or.inl (Finset.mem_toList.mpr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mpr h)))
  · intro x
    apply mem_append_two
    rcases hcover x with h | rfl | rfl | h
    · exact Or.inl (Finset.mem_toList.mpr h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mpr h)))

/-- G11 (order-level direction): if the gains are invariant for
    every duplicate-free list containing all players, then all second
    differences vanish: the two orders differing only by the consecutive
    swap of `i` and `j` give the same marginal gain to `i`, and
    `exchange_i` identifies the difference with the marginal gain at
    `insert j S` minus that at `S`. -/
theorem secondDiff_zero_of_orderGain_invariant (G : TUGame N)
    (h : ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i)
    {i j : N} {S : Finset N} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    secondDiff G i j S = 0 := by
  obtain ⟨hnd1, hnd2, hcov1, hcov2⟩ := orders_valid S hij hi hj
  have hinv := h (S.toList ++ i :: j :: (restAfter S i j).toList)
    (S.toList ++ j :: i :: (restAfter S i j).toList) hnd1 hnd2 hcov1 hcov2 i
  have hpred1 : predecessors (S.toList ++ i :: j :: (restAfter S i j).toList) i = S := by
    have hnot : ∀ x ∈ S.toList, x ≠ i := by
      intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
    rw [predecessors_append_cons S.toList i (j :: (restAfter S i j).toList) hnot,
      Finset.toList_toFinset]
  have hpred2 : predecessors (S.toList ++ j :: i :: (restAfter S i j).toList) i =
      insert j S := by
    have hnot : ∀ x ∈ S.toList, x ≠ i := by
      intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
    rw [predecessors_append_cons_cons S.toList j i (restAfter S i j).toList hnot hij.symm]
    simp [List.toFinset_append, Finset.toList_toFinset]
  unfold orderGain at hinv
  rw [hpred1, hpred2] at hinv
  have hexch := exchange_i G (j := j) (S := S) hij.symm hi hj
  rw [hinv] at hexch
  simp only [sub_self] at hexch
  exact hexch.symm

/-- G11: invariance of the gains over all complete orders (duplicate-free
    lists containing all players) implies additivity. -/
theorem additive_of_orderGain_invariant (G : TUGame N)
    (h : ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i) :
    Additive G :=
  (secondDiff_zero_iff_additive G).mp
    (fun i j S hij hi hj => secondDiff_zero_of_orderGain_invariant G h hij hi hj)

/-- G11 (converse, already contained in `LoiV`): an additive game has
    invariant gains, since every gain equals `v {i}` in any order. -/
theorem orderGain_invariant_of_additive (G : TUGame N) (hG : Additive G) :
    ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i := by
  intro π₁ π₂ _ _ _ _ i
  have h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0 :=
    fun i j S hij hi hj => secondDiff_zero_of_additive G hG hij hi hj
  rw [orderGain_eq_singleton_of_secondDiff_zero G h π₁ i,
    orderGain_eq_singleton_of_secondDiff_zero G h π₂ i]

/-- G11: full equivalence — invariant gains over complete orders if and
    only if the game is additive. -/
theorem additive_iff_orderGain_invariant (G : TUGame N) :
    Additive G ↔
      ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
        ∀ i, orderGain G π₁ i = orderGain G π₂ i :=
  ⟨orderGain_invariant_of_additive G, fun h => additive_of_orderGain_invariant G h⟩

/--   Counterexample that compiles: two players, `v {0} = v {1} = 1` and
    `v {0,1} = 3`. The order matters — player 0's marginal gain is 2
    when entering after 1, 1 when entering first; the theorem states
    the difference (`≠`). -/
def synergyGame : TUGame (Fin 2) where
  v := fun S => (S.card : ℝ) + if S = Finset.univ then 1 else 0
  empty_zero := by
    have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [Finset.card_empty, hne]

theorem synergy_secondDiff_ne_zero :
    secondDiff synergyGame 0 1 ∅ ≠ 0 := by
  have h_univ : insert (0 : Fin 2) (insert (1 : Fin 2) (∅ : Finset (Fin 2))) = Finset.univ := by decide
  have h01 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by decide
  have h10 : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h01u : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  unfold secondDiff synergyGame
  simp [h_univ, h01, h10, hne, h01u]
  norm_num

theorem synergy_marginal_differs :
    synergyGame.marginalContribution (0 : Fin 2) ({1} : Finset (Fin 2)) ≠
    synergyGame.marginalContribution (0 : Fin 2) ∅ := by
  have h01 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold synergyGame
  simp [h01, hne]

theorem synergy_not_additive : ¬ Additive synergyGame := by
  intro hG
  exact synergy_secondDiff_ne_zero
    (secondDiff_zero_of_additive synergyGame hG (by decide) (by simp) (by simp))

end LoiV
