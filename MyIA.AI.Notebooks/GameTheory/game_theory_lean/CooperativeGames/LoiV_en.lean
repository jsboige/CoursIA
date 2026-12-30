/-
  CooperativeGames.LoiV — the first sentence of law V (EPIC #12204, tranche A19)
  =============================================================================

  Statement (A18, §6): every entry order gives the same gains if and only
  if the game is additive. Here "the gain of a player in an order" is their
  marginal contribution to the set of their predecessors; as all orders are
  scanned, that predecessor set ranges over every subset not containing the
  player. The equivalence is therefore proved at the coalition level
  (exchange lemma, then induction on the predecessor coalition), and carried
  to orders by `orderGain_eq_singleton`. The converse at order level
  (independence of gains ⇒ vanishing second differences) is not proved
  here; it follows from the exchange lemma.

  What is proved here:
  - the exchange lemma: swapping two consecutive entries changes the gain
    of each of the two by the second difference, and does not change the
    predecessor coalition of the other players (their marginal gain is a
    function of that coalition alone);
  - the equivalence: all second differences vanish if and only if the game
    is additive (weights `w i = v {i}`);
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
