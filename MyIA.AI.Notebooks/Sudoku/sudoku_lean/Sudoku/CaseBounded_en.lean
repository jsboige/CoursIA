import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Propagation_en
import Sudoku.Chains_en
import Sudoku.Wings_en

/-!
# Sudoku.CaseBounded — the "bounded-case" rules: XY-Chain, W-Wing, Empty Rectangle

T5g tranche of #31021 (part 4 of EPIC #26242, child issue #35233), in the
`sudoku_lean` lake of the `Sudoku` series. The Python solver (`inference_trace.py`,
rules `_xy_chain`, `_w_wing` and `_empty_rectangle`) eliminates by **dichotomy**:
two cases for the first cell of the chain, two cases for a value in a strong-link
unit, or pivot true / target true. Unlike the alternating chains of
`Sudoku.Chains`, none of these patterns requires induction on a free length:
each proof is a bounded case analysis.

## Honest framing (G.3/G.9)

As with `Sudoku.Wings`, the value premises are stated **at the solution level**
(`∀ σ, State.Compatible → …`): the Lean `candidateBoard` board is the
**initial** board, it cannot express the working grid (candidates progressively
restricted) of the Python solver. The statements are therefore weaker than the
Python rules — which suffices for soundness: a weaker rule eliminates less, so
it cannot be false.

## Witnesses and counterexamples

Each rule comes with a concrete **witness** (the pattern does fire the
elimination) and at least one **counterexample** (the target's geometry is
essential: if it sees only one end of the pattern, a compatible solution carries
the value in the target). The boards are small (`Fin 7` cells, `Fin 2` to
`Fin 3` values); finite checks are discharged by computation (`decide`).
-/

namespace Sudoku_en

variable {ι V : Type*}

/-- The "peer" relation is symmetric. -/
theorem IsPeer.symm {scopes : Scopes ι} {c c' : ι} (h : IsPeer scopes c c') :
    IsPeer scopes c' c := by
  obtain ⟨hne, s, hs, hcs, hc's⟩ := h
  exact ⟨fun hEq => hne hEq.symm, s, hs, hc's, hcs⟩

/-! ## XY-Chain -/

/-- **XY-chain** on value `z`, from `start` to `c`, with final value `v`: the
    first cell carries `z` or its next value, and each next link is a peer of the
    previous one and carries the previous link's value or its own.
    `XYChain scopes st z start c v` says: *if the start cell does not carry `z`,
    then `c` carries `v`*. The chain `start` alone (first link) is the
    `start` constructor; each extension by a bivalue peer cell is `extend`. -/
inductive XYChain (scopes : Scopes ι) (st : State ι V) (z : V) : ι → ι → V → Prop where
  | start {c : ι} {x : V}
      (hvals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ c = z ∨ σ c = x) :
      XYChain scopes st z c c x
  | extend {start c d : ι} {x y : V} (h : XYChain scopes st z start c x)
      (hpeer : IsPeer scopes c d)
      (hvals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ d = x ∨ σ d = y) :
      XYChain scopes st z start d y

/-- **Endpoint of an XY-chain.** If the start cell does not carry `z`, the chain
    propagates the constraint link by link (each link, a peer of the previous
    one, cannot reuse its value, it takes the next one): the arrival cell carries
    the final value. Proof by induction on the derivation. -/
theorem xyChain_endpoint [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start c : ι} {v : V} (h : XYChain scopes st z start c v) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ start ≠ z → σ c = v := by
  induction h with
  | start hvals =>
      intro σ hσ hne
      rcases hvals σ hσ with h | h
      · exact absurd h hne
      · exact h
  | extend h hpeer hvals ih =>
      rename_i start c d x y
      intro σ hσ hne
      have hc : σ c = x := ih σ hσ hne
      have hne_x : σ d ≠ x :=
        peer_excludes_value scopes σ hσ.1 c d x hpeer hc
      rcases hvals σ hσ with h | h
      · exact absurd h hne_x
      · exact h

/-- **XY-Chain.** A cell that sees **both endpoints** of an XY-chain closed on
    `z` (the arrival cell carries `z` when the start cell does not) cannot carry
    `z`: if the start cell carries `z`, the target sees it and cannot carry it;
    otherwise the arrival carries `z` and the target sees it. The Python solver
    restricts targets to cells outside the chain; soundness does not need that. -/
theorem xy_chain_elim [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start last t : ι} (h : XYChain scopes st z start last z)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t last) :
    ∀ (σ : Solution ι V), State.Compatible scopes st σ → σ t ≠ z := by
  intro σ hσ
  by_cases hstart : σ start = z
  · exact peer_excludes_value scopes σ hσ.1 start t z ht0.symm hstart
  · exact peer_excludes_value scopes σ hσ.1 last t z ht1.symm
      (xyChain_endpoint h σ hσ hstart)

/-- Justified XY-Chain: the elimination of `z` in `t` is grounded in the candidate board. -/
theorem xy_chain_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start last t : ι} (h : XYChain scopes st z start last z)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t last) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) :=
  Justified.elim (fun σ hb =>
    xy_chain_elim h ht0 ht1 σ (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- An XY-Chain elimination preserves **exactly** the set of compatible solutions. -/
theorem xy_chain_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start last t : ι} (h : XYChain scopes st z start last z)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t last) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xy_chain_elim_justified h ht0 ht1)

/-! ## W-Wing -/

/-- The **W-Wing** pattern: two wings `w₁`, `w₂` carrying the same pair `{x, y}`,
    and a strong-link unit whose two positions `a`, `b` carry `x` in at least one
    of the cases. The premises are stated at the compatible-solution level, not
    at the initial-board level (G.3/G.9 framing). -/
structure WWing (scopes : Scopes ι) (st : State ι V)
    (w₁ w₂ a b : ι) (x y : V) where
  /-- The first wing sees the first unit position. -/
  wing₁_peer_a : IsPeer scopes w₁ a
  /-- The second wing sees the second unit position. -/
  wing₂_peer_b : IsPeer scopes w₂ b
  /-- The two values are distinct. -/
  values_distinct : x ≠ y
  /-- In every compatible solution, the first wing carries `x` or `y`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ w₁ = x ∨ σ w₁ = y
  /-- In every compatible solution, the second wing carries `x` or `y`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ w₂ = x ∨ σ w₂ = y
  /-- In every compatible solution, one of the two unit positions carries `x`. -/
  unit : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ a = x ∨ σ b = x

/-- **W-Wing soundness.** If `t` is a peer of both wings, then no compatible
    solution carries `y` in `t`: in the case where `a` carries `x`, the wing
    `w₁` (a peer of `a`) cannot carry `x`, so it carries `y`, and `t` (a peer
    of `w₁`) cannot carry `y`; symmetric on `b`. -/
theorem w_wing_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {w₁ w₂ a b : ι} {x y : V}
    (W : WWing scopes st w₁ w₂ a b x y)
    (t : ι) (ht₁ : IsPeer scopes w₁ t) (ht₂ : IsPeer scopes w₂ t) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t y) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  rcases W.unit σ hcompat with ha | hb
  · have hne : σ w₁ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 a w₁ x W.wing₁_peer_a.symm ha
    rcases W.wing₁_vals σ hcompat with h1x | h1y
    · exact absurd h1x hne
    · exact peer_excludes_value scopes σ hcompat.1 w₁ t y ht₁ h1y
  · have hne : σ w₂ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 b w₂ x W.wing₂_peer_b.symm hb
    rcases W.wing₂_vals σ hcompat with h2x | h2y
    · exact absurd h2x hne
    · exact peer_excludes_value scopes σ hcompat.1 w₂ t y ht₂ h2y

/-- A W-Wing elimination preserves **exactly** the set of compatible solutions. -/
theorem w_wing_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {w₁ w₂ a b : ι} {x y : V}
    (W : WWing scopes st w₁ w₂ a b x y)
    (t : ι) (ht₁ : IsPeer scopes w₁ t) (ht₂ : IsPeer scopes w₂ t) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t y))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (w_wing_elim_justified W t ht₁ ht₂)

/-! ## Empty Rectangle -/

/-- The **Empty Rectangle** pattern: the spots of a value `v` in the block
    `block` are confined to the cells `spots`, all on `rowCells` or on
    `colCells` (L-shape). A strong link of `v` joins the **pivot** (on
    `rowCells`) to the cell `strong`; the target `t` sees `strong` and all the
    `colCells` spots. The premises are stated at the compatible-solution level,
    not at the initial-board level (G.3/G.9 framing). -/
structure EmptyRectangle (scopes : Scopes ι) (st : State ι V)
    (pivot strong t : ι) (v : V)
    (spots rowCells colCells block : Finset ι) where
  /-- The pivot's strong link to `strong` on value `v`. -/
  strong_link : StrongLink scopes st v pivot strong
  /-- The target sees the second end of the strong link. -/
  strong_peer_t : IsPeer scopes strong t
  /-- Each spot is on the row or on the column of the empty rectangle. -/
  spots_mem : ∀ c ∈ spots, c ∈ rowCells ∨ c ∈ colCells
  /-- The pivot sees each spot of the row. -/
  pivot_peer_row : ∀ c ∈ spots, c ∈ rowCells → IsPeer scopes pivot c
  /-- The target sees each spot of the column. -/
  t_peer_col : ∀ c ∈ spots, c ∈ colCells → IsPeer scopes t c
  /-- Value `v` is present in the block. -/
  present : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ block, σ c = v
  /-- Every cell of the block carrying `v` is a spot. -/
  confine : ∀ (σ : Solution ι V), State.Compatible scopes st σ →
    ∀ c ∈ block, σ c = v → c ∈ spots

/-- **Empty Rectangle soundness.** The target `t` cannot carry `v`: if it did,
    `strong` (a peer of `t`) would not carry it, so the pivot would carry it
    (strong link); the pivot excludes `v` from all row spots and `t` from all
    column spots, so no spot carries `v` — contradicting the presence of `v` in
    the block. -/
theorem empty_rectangle_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {v : V}
    {pivot strong t : ι} {spots rowCells colCells block : Finset ι}
    (E : EmptyRectangle scopes st pivot strong t v spots rowCells colCells block) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t v) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  intro htv
  have hstrong_ne : σ strong ≠ v :=
    peer_excludes_value scopes σ hcompat.1 t strong v E.strong_peer_t.symm htv
  have hpivot : σ pivot = v :=
    (strongLink_exactly_one E.strong_link σ hcompat).mpr hstrong_ne
  obtain ⟨c, hcblock, hcv⟩ := E.present σ hcompat
  have hcspots : c ∈ spots := E.confine σ hcompat c hcblock hcv
  rcases E.spots_mem c hcspots with hrow | hcol
  · exact peer_excludes_value scopes σ hcompat.1 pivot c v
      (E.pivot_peer_row c hcspots hrow) hpivot hcv
  · exact peer_excludes_value scopes σ hcompat.1 t c v
      (E.t_peer_col c hcspots hcol) htv hcv

/-- An Empty Rectangle elimination preserves **exactly** the set of compatible solutions. -/
theorem empty_rectangle_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {v : V}
    {pivot strong t : ι} {spots rowCells colCells block : Finset ι}
    (E : EmptyRectangle scopes st pivot strong t v spots rowCells colCells block) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (empty_rectangle_elim_justified E)

/-! ## Witnesses and counterexamples -/

/-- Trichotomy on `Fin 3`: every value is `0`, `1` or `2`. -/
private theorem fin3_cases {a : Fin 3} : a = 0 ∨ a = 1 ∨ a = 2 := by
  have hN : (a : ℕ) < 3 := a.isLt
  have h : (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- If `a ≠ 1`, then `a = 0 ∨ a = 2` (on `Fin 3`). -/
private theorem fin3_ne_one {a : Fin 3} (h : a ≠ 1) : a = 0 ∨ a = 2 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact Or.inl h0
  · exact absurd h1 h
  · exact Or.inr h2

/-- If `a ≠ 2`, then `a = 0 ∨ a = 1` (on `Fin 3`). -/
private theorem fin3_ne_two {a : Fin 3} (h : a ≠ 2) : a = 0 ∨ a = 1 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr h1
  · exact absurd h2 h

/-- If `a ≠ 0`, then `a = 1 ∨ a = 2` (on `Fin 3`). -/
private theorem fin3_ne_zero {a : Fin 3} (h : a ≠ 0) : a = 1 ∨ a = 2 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact absurd h0 h
  · exact Or.inl h1
  · exact Or.inr h2

/-! ### XY-Chain witness -/

/-- The XY-Chain witness scopes (cells `0` to `6`, values `0` to `2`). The chain
    `0 → 1 → 2` is closed on `z = 2`; the target `3` sees both endpoints. The
    scopes `{0, 5}`, `{1, 4}`, `{2, 6}` carry the clues `1`, `2`, `0` that bound
    each link to its pair. -/
def xyChainScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 3}, {2, 3}, {0, 5}, {1, 4}, {2, 6}}

/-- The XY-Chain witness state: cell `4` carries `2`, cell `5` carries `1`, cell
    `6` carries `0`; cells `0`, `1`, `2`, `3` are free. -/
def xyChainState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 1 else if c = 6 then some 0 else none

/-- The first cell `0` of the witness carries `2` or `0` (cell `5` carries `1`
    and is a peer of `0`). -/
private theorem xyChain_first_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 0 = 2 ∨ σ 0 = 0 := by
  have h5 : σ 5 = 1 := hσ.2 5 1 (by simp [xyChainState])
  have hne : σ 0 ≠ 1 :=
    peer_excludes_value xyChainScopes σ hσ.1 5 0 1 (by decide) h5
  rcases fin3_ne_one hne with h0 | h2
  · exact Or.inr h0
  · exact Or.inl h2

/-- The second link `1` of the witness carries `0` or `1` (cell `4` carries `2`
    and is a peer of `1`). -/
private theorem xyChain_second_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 1 = 0 ∨ σ 1 = 1 := by
  have h4 : σ 4 = 2 := hσ.2 4 2 (by simp [xyChainState])
  have hne : σ 1 ≠ 2 :=
    peer_excludes_value xyChainScopes σ hσ.1 4 1 2 (by decide) h4
  exact fin3_ne_two hne

/-- The last cell `2` of the witness carries `1` or `2` (cell `6` carries `0`
    and is a peer of `2`). -/
private theorem xyChain_last_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyChainState])
  have hne : σ 2 ≠ 0 :=
    peer_excludes_value xyChainScopes σ hσ.1 6 2 0 (by decide) h6
  exact fin3_ne_zero hne

/-- The witness XY-chain, closed on `z = 2`. -/
theorem xyChainWitness : XYChain xyChainScopes xyChainState 2 0 2 2 :=
  XYChain.extend (XYChain.extend (XYChain.start xyChain_first_vals)
    (by decide) xyChain_second_vals) (by decide) xyChain_last_vals

/-- The witness target `3` is free and `2` is still a candidate there: its only
    peers are cells `0` and `2`, both free. -/
private theorem xyChain_target_candidate :
    State.Candidate xyChainScopes xyChainState 3 2 := by
  refine ⟨by simp [xyChainState], ?_⟩
  intro c' hpeer
  have hc' : c' = 0 ∨ c' = 2 := by
    fin_cases c'
    · exact Or.inl rfl
    · exfalso; exact absurd hpeer (by decide)
    · exact Or.inr rfl
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
  rcases hc' with rfl | rfl <;> simp [xyChainState]

/-- The witness XY-Chain pattern justifies removing `2` from cell `3`, where `2`
    is still a candidate. -/
theorem witness_xy_chain_fires :
    (candidateBoard xyChainScopes xyChainState).cands 3 2 ∧
      Justified xyChainScopes (candidateBoard xyChainScopes xyChainState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyChain_target_candidate, ?_⟩
  apply xy_chain_elim_justified xyChainWitness (by decide) (by decide)

/-- **XY-Chain counterexample.** If the target sees only the first endpoint
    (here, the scope `{2, 3}` is removed), the elimination of `z` is no longer
    justified: a compatible solution carries `2` in `3`. -/
def xyChainCounterScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 3}, {0, 5}, {1, 4}, {2, 6}}

/-- A solution compatible with the witness state on the reduced scopes:
    `σ = (0, 1, 2, 2, 2, 1, 0)` — it carries `2` (the value `z`) in `t = 3`. -/
def xyChainCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 ∨ c = 5 then 1 else
    if c = 2 ∨ c = 3 ∨ c = 4 then 2 else 0

/-- The counterexample solution is compatible with the state on the reduced scopes. -/
private theorem xyChainCounterSolution_compatible :
    State.Compatible xyChainCounterScopes xyChainState xyChainCounterSolution := by
  constructor
  · intro s hs
    simp only [xyChainCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xyChainCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xyChainState, xyChainCounterSolution]

/-- On the reduced scopes, the elimination of `2` in `3` is **not** justified
    (the counterexample solution violates it). -/
theorem counterexample_xy_chain_target_blind_to_last :
    ¬ Justified xyChainCounterScopes
        (candidateBoard xyChainCounterScopes xyChainState) (Effect.elim 3 2) := by
  intro h
  have hcompat : State.Compatible xyChainCounterScopes xyChainState xyChainCounterSolution :=
    xyChainCounterSolution_compatible
  have hboard : Board.Compatible xyChainCounterScopes
      (candidateBoard xyChainCounterScopes xyChainState) xyChainCounterSolution :=
    (compatible_candidateBoard_iff xyChainCounterScopes xyChainState
      xyChainCounterSolution).mpr hcompat
  have hz : xyChainCounterSolution 3 = 2 := by simp [xyChainCounterSolution]
  cases h with
  | elim helim => exact helim xyChainCounterSolution hboard hz

/-! ### W-Wing witness -/

/-- The W-Wing witness scopes (cells `0` to `6`, values `0` to `2`). The wings
    `0` and `1` carry the pair `{0, 1}`; the unit `{2, 3}` carries `0` in one of
    its two positions. The target `4` sees both wings. The clues `5` and `6`
    (both `2`) bound the wings and the unit positions. -/
def wWingScopes : Scopes (Fin 7) :=
  {({0, 2} : Finset (Fin 7)), {1, 3}, {0, 4}, {1, 4}, {0, 5}, {1, 5}, {2, 3},
    {2, 6}, {3, 6}}

/-- The W-Wing witness state: cells `5` and `6` carry `2`; the others are free. -/
def wWingState : State (Fin 7) (Fin 3) := fun c =>
  if c = 5 ∨ c = 6 then some 2 else none

/-- The first wing `0` of the witness carries `0` or `1` (cell `5` carries `2`
    and is a peer of `0`). -/
private theorem wWing_wing₁_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible wWingScopes wWingState σ) : σ 0 = 0 ∨ σ 0 = 1 := by
  have h5 : σ 5 = 2 := hσ.2 5 2 (by simp [wWingState])
  have hne : σ 0 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 5 0 2 (by decide) h5
  exact fin3_ne_two hne

/-- The second wing `1` of the witness carries `0` or `1` (cell `5` carries `2`
    and is a peer of `1`). -/
private theorem wWing_wing₂_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible wWingScopes wWingState σ) : σ 1 = 0 ∨ σ 1 = 1 := by
  have h5 : σ 5 = 2 := hσ.2 5 2 (by simp [wWingState])
  have hne : σ 1 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 5 1 2 (by decide) h5
  exact fin3_ne_two hne

/-- One of the two unit positions `2`, `3` carries `0`: both are bounded to
    `{0, 1}` (cell `6` carries `2`) and they are peers. -/
private theorem wWing_unit (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible wWingScopes wWingState σ) : σ 2 = 0 ∨ σ 3 = 0 := by
  have h6 : σ 6 = 2 := hσ.2 6 2 (by simp [wWingState])
  have h2ne : σ 2 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 6 2 2 (by decide) h6
  have h3ne : σ 3 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 6 3 2 (by decide) h6
  have h23 : σ 2 ≠ σ 3 := by
    intro hEq
    have h : (2 : Fin 7) = 3 :=
      hσ.1 {2, 3} (by decide) (by decide) (by decide) hEq
    exact absurd h (by decide)
  rcases fin3_ne_two h2ne with h2 | h2
  · exact Or.inl h2
  · rcases fin3_ne_two h3ne with h3 | h3
    · exact Or.inr h3
    · exact absurd (h2.trans h3.symm) h23

/-- The witness W-Wing pattern, with `x = 0`, `y = 1`. -/
theorem wWingWitness : WWing wWingScopes wWingState 0 1 2 3 0 1 where
  wing₁_peer_a := by decide
  wing₂_peer_b := by decide
  values_distinct := by decide
  wing₁_vals := wWing_wing₁_vals
  wing₂_vals := wWing_wing₂_vals
  unit := wWing_unit

/-- The witness target `4` is free and `1` is still a candidate there: its only
    peers are the wings `0` and `1`, both free. -/
private theorem wWing_target_candidate :
    State.Candidate wWingScopes wWingState 4 1 := by
  refine ⟨by simp [wWingState], ?_⟩
  intro c' hpeer
  have hc' : c' = 0 ∨ c' = 1 := by
    fin_cases c'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
  rcases hc' with rfl | rfl <;> simp [wWingState]

/-- The witness W-Wing pattern justifies removing `1` from cell `4`, where `1`
    is still a candidate. -/
theorem witness_w_wing_fires :
    (candidateBoard wWingScopes wWingState).cands 4 1 ∧
      Justified wWingScopes (candidateBoard wWingScopes wWingState) (Effect.elim 4 1) := by
  refine ⟨Or.inr wWing_target_candidate, ?_⟩
  apply w_wing_elim_justified wWingWitness 4 (by decide) (by decide)

/-- **W-Wing counterexample.** If the target sees only the first wing (here, the
    scope `{1, 4}` is removed), the elimination of `y` is no longer justified: a
    compatible solution carries `1` in `4`. -/
def wWingCounterScopes : Scopes (Fin 7) :=
  {({0, 2} : Finset (Fin 7)), {1, 3}, {0, 4}, {0, 5}, {1, 5}, {2, 3},
    {2, 6}, {3, 6}}

/-- A solution compatible with the witness state on the reduced scopes:
    `σ = (0, 1, 1, 0, 1, 2, 2)` — it carries `1` (the value `y`) in `t = 4`. -/
def wWingCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 ∨ c = 3 then 0 else if c = 1 ∨ c = 2 ∨ c = 4 then 1 else 2

/-- The counterexample solution is compatible with the state on the reduced scopes. -/
private theorem wWingCounterSolution_compatible :
    State.Compatible wWingCounterScopes wWingState wWingCounterSolution := by
  constructor
  · intro s hs
    simp only [wWingCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [wWingCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [wWingState, wWingCounterSolution]

/-- On the reduced scopes, the elimination of `1` in `4` is **not** justified
    (the counterexample solution violates it). -/
theorem counterexample_w_wing_target_blind_to_wing₂ :
    ¬ Justified wWingCounterScopes
        (candidateBoard wWingCounterScopes wWingState) (Effect.elim 4 1) := by
  intro h
  have hcompat : State.Compatible wWingCounterScopes wWingState wWingCounterSolution :=
    wWingCounterSolution_compatible
  have hboard : Board.Compatible wWingCounterScopes
      (candidateBoard wWingCounterScopes wWingState) wWingCounterSolution :=
    (compatible_candidateBoard_iff wWingCounterScopes wWingState
      wWingCounterSolution).mpr hcompat
  have hy : wWingCounterSolution 4 = 1 := by simp [wWingCounterSolution]
  cases h with
  | elim helim => exact helim wWingCounterSolution hboard hy

/-! ### Empty Rectangle witness -/

/-- If `a ≠ 1`, `a ≠ 2` and `a ≠ 3` on `Fin 4`, then `a = 0`. -/
private theorem fin4_of_ne_123 {a : Fin 4} (h1 : a ≠ 1) (h2 : a ≠ 2) (h3 : a ≠ 3) :
    a = 0 := by
  have hN : (a : ℕ) < 4 := a.isLt
  have hn1 : (a : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
  have hn2 : (a : ℕ) ≠ 2 := fun h => h2 (Fin.ext h)
  have hn3 : (a : ℕ) ≠ 3 := fun h => h3 (Fin.ext h)
  have : (a : ℕ) = 0 := by omega
  exact Fin.ext this

/-- The Empty Rectangle witness scopes (cells `0` to `8`, values `0` to `3`).
    The block `{0, 1, 2, 3}` is a full-house scope (4 cells, 4 values): `v = 0`
    is present there in every solution. The pivot `4` sees the row spots `0`
    and `3`; the target `6` sees the column spots `1` and `2` and the strong
    link's cell `5`. Cells `5`, `7`, `8` carry `1`, `2`, `3`: they bound the
    pivot to `0`. -/
def erScopes : Scopes (Fin 9) :=
  {({0, 1, 2, 3} : Finset (Fin 9)), ({0, 4} : Finset (Fin 9)),
    ({3, 4} : Finset (Fin 9)), ({1, 6} : Finset (Fin 9)),
    ({2, 6} : Finset (Fin 9)), ({4, 5} : Finset (Fin 9)),
    ({5, 6} : Finset (Fin 9)), ({4, 7} : Finset (Fin 9)),
    ({4, 8} : Finset (Fin 9))}

/-- The Empty Rectangle witness state: cell `5` carries `1`, cell `7` carries
    `2`, cell `8` carries `3`; the other cells are free. -/
def erState : State (Fin 9) (Fin 4) := fun c =>
  if c = 5 then some 1 else if c = 7 then some 2 else if c = 8 then some 3 else none

/-- The witness pivot `4` carries `0`: its peers `5`, `7`, `8` carry `1`, `2`,
    `3`. -/
private theorem er_pivot_zero (σ : Solution (Fin 9) (Fin 4))
    (hσ : State.Compatible erScopes erState σ) : σ 4 = 0 := by
  have h5 : σ 5 = 1 := hσ.2 5 1 (by simp [erState])
  have h7 : σ 7 = 2 := hσ.2 7 2 (by simp [erState])
  have h8 : σ 8 = 3 := hσ.2 8 3 (by simp [erState])
  have hne1 : σ 4 ≠ 1 :=
    peer_excludes_value erScopes σ hσ.1 5 4 1 (by decide) h5
  have hne2 : σ 4 ≠ 2 :=
    peer_excludes_value erScopes σ hσ.1 7 4 2 (by decide) h7
  have hne3 : σ 4 ≠ 3 :=
    peer_excludes_value erScopes σ hσ.1 8 4 3 (by decide) h8
  exact fin4_of_ne_123 hne1 hne2 hne3

/-- The witness strong link: the scope `{4, 5}` has no fixed `0`, its only
    candidates for `0` are `4` and `5`, and `0` is present there. -/
private theorem er_strong_link : StrongLink erScopes erState 0 4 5 := by
  refine ⟨{4, 5}, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp [erState]
  · intro c hc _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  · intro σ hσ
    exact ⟨4, by decide, er_pivot_zero σ hσ⟩

/-- The witness Empty Rectangle pattern. -/
theorem erWitness : EmptyRectangle erScopes erState 4 5 6 0
    {0, 1, 2, 3} {0, 3, 4} {1, 2, 6} {0, 1, 2, 3} where
  strong_link := er_strong_link
  strong_peer_t := by decide
  spots_mem := by decide
  pivot_peer_row := by decide
  t_peer_col := by decide
  present := fun σ hσ =>
    full_house_present σ {0, 1, 2, 3} 0 (by decide)
      (hσ.1 {0, 1, 2, 3} (by decide))
  confine := fun σ _ c hc _ => hc

/-- The witness target `6` is free and `0` is still a candidate there: its peers
    are `1`, `2` (free) and `5` (fixed to `1`, not `0`). -/
private theorem er_target_candidate :
    State.Candidate erScopes erState 6 0 := by
  refine ⟨by simp [erState], ?_⟩
  intro c' hpeer
  have hc' : c' = 1 ∨ c' = 2 ∨ c' = 5 := by
    fin_cases c'
    · exfalso; exact absurd hpeer (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
    · exfalso; exact absurd hpeer (by decide)
  rcases hc' with rfl | rfl | rfl <;> simp [erState]

/-- The witness Empty Rectangle pattern justifies removing `0` from cell `6`,
    where `0` is still a candidate. -/
theorem witness_empty_rectangle_fires :
    (candidateBoard erScopes erState).cands 6 0 ∧
      Justified erScopes (candidateBoard erScopes erState) (Effect.elim 6 0) := by
  refine ⟨Or.inr er_target_candidate, ?_⟩
  exact empty_rectangle_elim_justified erWitness

/-- **Empty Rectangle counterexample.** If the pivot does not see the row spot
    `0` (here, the scope `{0, 4}` is removed), the elimination of `v` is no
    longer justified: a compatible solution carries `0` in `6`. -/
def erCounterScopes : Scopes (Fin 9) :=
  {({0, 1, 2, 3} : Finset (Fin 9)), ({3, 4} : Finset (Fin 9)),
    ({1, 6} : Finset (Fin 9)), ({2, 6} : Finset (Fin 9)),
    ({4, 5} : Finset (Fin 9)), ({5, 6} : Finset (Fin 9)),
    ({4, 7} : Finset (Fin 9)), ({4, 8} : Finset (Fin 9))}

/-- A solution compatible with the witness state on the reduced scopes:
    `σ = (0, 1, 2, 3, 0, 1, 0, 2, 3)` — it carries `0` (the value `v`) in
    `t = 6`. -/
def erCounterSolution : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 ∨ c = 4 ∨ c = 6 then 0 else if c = 1 ∨ c = 5 then 1 else
    if c = 2 ∨ c = 7 then 2 else 3

/-- The counterexample solution is compatible with the state on the reduced scopes. -/
private theorem erCounterSolution_compatible :
    State.Compatible erCounterScopes erState erCounterSolution := by
  constructor
  · intro s hs
    simp only [erCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [erCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [erState, erCounterSolution]

/-- On the reduced scopes, the elimination of `0` in `6` is **not** justified
    (the counterexample solution violates it). -/
theorem counterexample_empty_rectangle_pivot_blind_to_row :
    ¬ Justified erCounterScopes
        (candidateBoard erCounterScopes erState) (Effect.elim 6 0) := by
  intro h
  have hcompat : State.Compatible erCounterScopes erState erCounterSolution :=
    erCounterSolution_compatible
  have hboard : Board.Compatible erCounterScopes
      (candidateBoard erCounterScopes erState) erCounterSolution :=
    (compatible_candidateBoard_iff erCounterScopes erState
      erCounterSolution).mpr hcompat
  have hv : erCounterSolution 6 = 0 := by simp [erCounterSolution]
  cases h with
  | elim helim => exact helim erCounterSolution hboard hv

end Sudoku_en
