import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Propagation

/-!
# Sudoku.Wings — soundness des règles à « aile » : XY-Wing et XYZ-Wing

Volet T5e de l'EPIC #26242 (issue #29197), dans le lake `sudoku_lean` de la série
`Sudoku`. Le solveur Python (`inference_trace.py`, règles `_xy_wing` et `_xyz_wing`)
détecte deux motifs d'élimination par « ailes » :

- **XY-Wing** : un **pivot** à deux candidats `{x, y}`, et **deux ailes**, paires du
  pivot, à deux candidats `{x, z}` et `{y, z}`. Une case qui voit **les deux ailes**
  ne peut porter `z`.
- **XYZ-Wing** : un **pivot** à **trois** candidats `{x, y, z}`, et deux ailes, paires
  du pivot, à deux candidats `{x, z}` et `{y, z}`. Une case qui voit **le pivot et les
  deux ailes** ne peut porter `z`.

Ce module prouve la **soundness** de ces deux règles dans le cadre abstrait de
`Sudoku.Basic` : retirer `z` d'une case **ne supprime aucune solution compatible**.
La clé de voûte est la même que pour la propagation (`Sudoku.Propagation`) :
`peer_excludes_value` — une cellule qui porte une valeur l'exclut de toutes ses
paires.

**Cadrage honnête (G.3/G.9).** Les prémisses de valeur sont énoncées **au niveau des
solutions** (`∀ σ, State.Compatible → …`) : le plateau `candidateBoard` du formalisme
Lean est le plateau **initial**, il ne peut pas exprimer la grille de travail (candidats
restreints au fil de l'eau) du solveur Python. Les deux énoncés sont donc **plus
faibles** que les règles Python — ce qui suffit pour la soundness : une règle plus
faible élimine moins, donc ne peut pas être fausse.

**Témoins.** Le module fournit, pour chaque règle, un **témoin concret** (le motif
déclenche bien l'élimination) et un **contre-exemple** (la géométrie de la cible est
indispensable : si elle ne voit qu'une seule aile, ou le pivot seul, l'élimination
n'est plus justifiée).
-/

namespace Sudoku

variable {ι V : Type*}

/-- `IsPeer` est décidable dès que `ι` est fini et possède une égalité décidable.
    C'est la base des `by decide` sur les géométries concrètes (témoin et
    contre-exemples) : `∃ s ∈ scopes, c ∈ s ∧ c' ∈ s` est décidable car `scopes`
    est une `Finset`. -/
instance isPeerDecidable [Fintype ι] [DecidableEq ι]
    (scopes : Scopes ι) (c c' : ι) : Decidable (IsPeer scopes c c') := by
  unfold IsPeer
  -- `c ≠ c'` et `∃ s ∈ scopes, c ∈ s ∧ c' ∈ s` sont décidables par les
  -- instances habituelles (égalité décidable + `Fintype ι`) : la conjonction
  -- l'est donc automatiquement.
  infer_instance

/-! ## XY-Wing -/

/-- Le motif **XY-Wing** : un pivot à deux valeurs `{x, y}`, deux ailes paires du
    pivot, à deux valeurs `{x, z}` et `{y, z}`. Les prémisses sont énoncées au niveau
    des solutions compatibles, pas au niveau du plateau initial (cadrage G.3/G.9). -/
structure XYWing (scopes : Scopes ι) (st : State ι V)
    (pivot wing₁ wing₂ : ι) (x y z : V) where
  /-- La première aile est paire du pivot. -/
  pivot_peer_wing₁ : IsPeer scopes pivot wing₁
  /-- La seconde aile est paire du pivot. -/
  pivot_peer_wing₂ : IsPeer scopes pivot wing₂
  /-- Les trois valeurs sont distinctes. -/
  values_distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z
  /-- Dans toute solution compatible, le pivot porte `x` ou `y`. -/
  pivot_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ pivot = x ∨ σ pivot = y
  /-- Dans toute solution compatible, la première aile porte `x` ou `z`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₁ = x ∨ σ wing₁ = z
  /-- Dans toute solution compatible, la seconde aile porte `y` ou `z`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₂ = y ∨ σ wing₂ = z

/-- **Soundness de l'XY-Wing.** Si `t` est paire des deux ailes, alors **aucune**
    solution compatible ne porte `z` en `t` : retirer `z` des candidats de `t` ne
    supprime aucune solution.

    **Preuve.** Dans une solution compatible, le pivot porte `x` ou `y`. S'il porte
    `x`, la première aile (paire du pivot) ne peut pas porter `x`, elle porte donc
    `z`, et `t` (paire de cette aile) ne peut pas porter `z`. S'il porte `y`, on
    raisonne symétriquement sur la seconde aile. (Les deux ailes n'ont **pas** à
    être paires l'une de l'autre — la règle Python est sound comme elle est écrite.) -/
theorem xy_wing_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  rcases W.pivot_vals σ hcompat with hpx | hpy
  · have hne : σ wing₁ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₁ x W.pivot_peer_wing₁ hpx
    rcases W.wing₁_vals σ hcompat with h1x | h1z
    · exact absurd h1x hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₁ t z ht₁ h1z
  · have hne : σ wing₂ ≠ y :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₂ y W.pivot_peer_wing₂ hpy
    rcases W.wing₂_vals σ hcompat with h2y | h2z
    · exact absurd h2y hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₂ t z ht₂ h2z

/-- Une élimination par XY-Wing préserve **exactement** l'ensemble des solutions
    compatibles. -/
theorem xy_wing_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xy_wing_elim_justified W t ht₁ ht₂)

/-! ## XYZ-Wing -/

/-- Le motif **XYZ-Wing** : un pivot à **trois** valeurs `{x, y, z}`, deux ailes
    paires du pivot à deux valeurs `{x, z}` et `{y, z}`. -/
structure XYZWing (scopes : Scopes ι) (st : State ι V)
    (pivot wing₁ wing₂ : ι) (x y z : V) where
  /-- La première aile est paire du pivot. -/
  pivot_peer_wing₁ : IsPeer scopes pivot wing₁
  /-- La seconde aile est paire du pivot. -/
  pivot_peer_wing₂ : IsPeer scopes pivot wing₂
  /-- Les trois valeurs sont distinctes. -/
  values_distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z
  /-- Dans toute solution compatible, le pivot porte `x`, `y` ou `z`. -/
  pivot_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ pivot = x ∨ σ pivot = y ∨ σ pivot = z
  /-- Dans toute solution compatible, la première aile porte `x` ou `z`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₁ = x ∨ σ wing₁ = z
  /-- Dans toute solution compatible, la seconde aile porte `y` ou `z`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ →
    σ wing₂ = y ∨ σ wing₂ = z

/-- **Soundness de l'XYZ-Wing.** Si `t` est paire **du pivot et des deux ailes**,
    alors aucune solution compatible ne porte `z` en `t`.

    **Preuve.** Dans une solution compatible, le pivot porte `x`, `y` ou `z`. S'il
    porte `z`, `t` (paire du pivot) ne peut pas porter `z`. S'il porte `x`, la
    première aile ne peut pas porter `x`, elle porte `z`, et `t` ne peut pas porter
    `z`. S'il porte `y`, symétrique sur la seconde aile. -/
theorem xyz_wing_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYZWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht_p : IsPeer scopes pivot t)
    (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) := by
  apply Justified.elim
  intro σ hσ
  have hcompat : State.Compatible scopes st σ :=
    (compatible_candidateBoard_iff scopes st σ).mp hσ
  rcases W.pivot_vals σ hcompat with hpx | hpy | hpz
  · have hne : σ wing₁ ≠ x :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₁ x W.pivot_peer_wing₁ hpx
    rcases W.wing₁_vals σ hcompat with h1x | h1z
    · exact absurd h1x hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₁ t z ht₁ h1z
  · have hne : σ wing₂ ≠ y :=
      peer_excludes_value scopes σ hcompat.1 pivot wing₂ y W.pivot_peer_wing₂ hpy
    rcases W.wing₂_vals σ hcompat with h2y | h2z
    · exact absurd h2y hne
    · exact peer_excludes_value scopes σ hcompat.1 wing₂ t z ht₂ h2z
  · exact peer_excludes_value scopes σ hcompat.1 pivot t z ht_p hpz

/-- Une élimination par XYZ-Wing préserve **exactement** l'ensemble des solutions
    compatibles. -/
theorem xyz_wing_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V}
    {pivot wing₁ wing₂ : ι} {x y z : V}
    (W : XYZWing scopes st pivot wing₁ wing₂ x y z)
    (t : ι) (ht_p : IsPeer scopes pivot t)
    (ht₁ : IsPeer scopes wing₁ t) (ht₂ : IsPeer scopes wing₂ t) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xyz_wing_elim_justified W t ht_p ht₁ ht₂)

/-! ## Témoin XY-Wing -/

/-- Les portées du témoin XY-Wing (cases `0` à `6`, valeurs `0` à `2`). La portée
    `{0, 1, 2}` porte le pivot `0` et les deux ailes `1` et `2` ; les portées `{0, 4}`,
    `{1, 5}`, `{2, 6}` fixent une valeur de référence (les « indices ») par une paire
    de cases ; les portées `{1, 3}` et `{2, 3}` rendent la cible `3` paire des deux
    ailes. -/
def xyWingScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 4}, {1, 5}, {2, 6}, {1, 3}, {2, 3}}

/-- L'état du témoin XY-Wing : la case `4` porte `2`, la case `5` porte `1`, la case
    `6` porte `0` ; les cases `0`, `1`, `2`, `3` sont libres. -/
def xyWingState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 1 else if c = 6 then some 0 else none

/-- Le pivot `0` du témoin XY-Wing ne peut porter `2` : la case `4` (paire du pivot)
    porte `2`. -/
private theorem xyWing_pivot_not_two (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 0 ≠ 2 := by
  have h4 : σ 4 = 2 := hσ.2 4 2 (by simp [xyWingState])
  exact peer_excludes_value xyWingScopes σ hσ.1 4 0 2 (by decide) h4

/-- Le pivot du témoin XY-Wing porte `0` ou `1`. -/
private theorem xyWing_pivot_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 0 = 0 ∨ σ 0 = 1 := by
  have hne : σ 0 ≠ 2 := xyWing_pivot_not_two σ hσ
  have hN : (σ 0 : ℕ) < 3 := (σ 0).isLt
  have hneN : (σ 0 : ℕ) ≠ 2 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h1 => exact Or.inr (Fin.ext h1)

/-- La première aile `1` du témoin XY-Wing porte `0` ou `2` (la case `5` porte `1`
    et est paire de `1`). -/
private theorem xyWing_wing₁_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 1 = 0 ∨ σ 1 = 2 := by
  have h5 : σ 5 = 1 := hσ.2 5 1 (by simp [xyWingState])
  have hne : σ 1 ≠ 1 := peer_excludes_value xyWingScopes σ hσ.1 5 1 1 (by decide) h5
  have hN : (σ 1 : ℕ) < 3 := (σ 1).isLt
  have hneN : (σ 1 : ℕ) ≠ 1 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- La seconde aile `2` du témoin XY-Wing porte `1` ou `2` (la case `6` porte `0` et
    est paire de `2`). -/
private theorem xyWing_wing₂_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyWingScopes xyWingState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyWingState])
  have hne : σ 2 ≠ 0 := peer_excludes_value xyWingScopes σ hσ.1 6 2 0 (by decide) h6
  have hN : (σ 2 : ℕ) < 3 := (σ 2).isLt
  have hneN : (σ 2 : ℕ) ≠ 0 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 2 : ℕ) = 1 ∨ (σ 2 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h1 => exact Or.inl (Fin.ext h1)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- La cible `3` du témoin XY-Wing est libre et `2` y est encore candidate : ses
    seules paires sont les cases `1` et `2`, toutes deux libres. -/
private theorem xyWing_target_candidate :
    State.Candidate xyWingScopes xyWingState 3 2 := by
  refine ⟨by simp [xyWingState], ?_⟩
  intro c' hpeer
  -- Les seules paires de la case `3` sont les cases `1` et `2`.
  have hc' : c' = 1 ∨ c' = 2 := by
    fin_cases c'
    · exfalso; exact absurd hpeer (by decide)   -- c' = 0
    · exact Or.inl rfl                            -- c' = 1
    · exact Or.inr rfl                            -- c' = 2
    · exfalso; exact absurd hpeer (by decide)     -- c' = 3
    · exfalso; exact absurd hpeer (by decide)     -- c' = 4
    · exfalso; exact absurd hpeer (by decide)     -- c' = 5
    · exfalso; exact absurd hpeer (by decide)     -- c' = 6
  rcases hc' with rfl | rfl <;> simp [xyWingState]

/-- Le motif XY-Wing du témoin, avec `x = 0`, `y = 1`, `z = 2`. -/
theorem xyWingWing : XYWing xyWingScopes xyWingState 0 1 2 0 1 2 where
  pivot_peer_wing₁ := by decide
  pivot_peer_wing₂ := by decide
  values_distinct := ⟨by decide, by decide, by decide⟩
  pivot_vals := xyWing_pivot_vals
  wing₁_vals := xyWing_wing₁_vals
  wing₂_vals := xyWing_wing₂_vals

/-- Le motif XY-Wing du témoin justifie de retirer `2` de la case `3`, où `2` est
    encore candidate. -/
theorem witness_xy_wing_fires :
    (candidateBoard xyWingScopes xyWingState).cands 3 2 ∧
      Justified xyWingScopes (candidateBoard xyWingScopes xyWingState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyWing_target_candidate, ?_⟩
  apply xy_wing_elim_justified xyWingWing 3 (by decide) (by decide)

/-- **Contre-exemple XY.** Si la cible ne voit **qu'une** aile (ici, on retire la
    portée `{2, 3}`), l'élimination de `z` n'est plus justifiée : il existe une
    solution compatible qui porte `z` en `t`. -/
def xyWingCounterScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 4}, {1, 5}, {2, 6}, {1, 3}}

/-- Une solution compatible avec l'état du témoin mais **pas** avec la portée `{2, 3}`
    retirée : `σ = (1, 0, 2, 2, 2, 1, 0)` — elle porte `2` (la valeur `z`) en `t = 3`. -/
def xyWingCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 then 0 else if c = 2 ∨ c = 3 ∨ c = 4 then 2 else
    if c = 5 then 1 else 0

/-- La solution du contre-exemple est compatible avec l'état sur les portées
    réduites. -/
private theorem xyWingCounterSolution_compatible :
    State.Compatible xyWingCounterScopes xyWingState xyWingCounterSolution := by
  constructor
  · intro s hs
    simp only [xyWingCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xyWingCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xyWingState, xyWingCounterSolution]

/-- Sur les portées réduites, l'élimination de `2` en `3` n'est **pas** justifiée
    (la solution du contre-exemple la viole). -/
theorem counterexample_xy_wing_target_blind_to_wing₂ :
    ¬ Justified xyWingCounterScopes
        (candidateBoard xyWingCounterScopes xyWingState) (Effect.elim 3 2) := by
  intro h
  have hcompat : State.Compatible xyWingCounterScopes xyWingState xyWingCounterSolution :=
    xyWingCounterSolution_compatible
  have hboard : Board.Compatible xyWingCounterScopes
      (candidateBoard xyWingCounterScopes xyWingState) xyWingCounterSolution :=
    (compatible_candidateBoard_iff xyWingCounterScopes xyWingState
      xyWingCounterSolution).mpr hcompat
  have hz : xyWingCounterSolution 3 = 2 := by simp [xyWingCounterSolution]
  cases h with
  | elim helim =>
      -- branche `elim` : `helim : ∀ σ, Compatible → σ 3 ≠ 2`, violée par le
      -- contre-exemple (qui porte `2` en `3`). La branche `place` est refermée
      -- automatiquement (`Effect.place _ _ = Effect.elim 3 2` est impossible).
      exact helim xyWingCounterSolution hboard hz

/-! ## Témoin XYZ-Wing -/

/-- Les portées du témoin XYZ-Wing (cases `0` à `6`, valeurs `0` à `3`). La portée
    `{0, 1, 2}` porte le pivot `0` et les deux ailes `1` et `2` ; la case `4` porte
    `1`, la case `5` porte `3`, la case `6` porte `0` ; les portées `{0, 3}`, `{1, 3}`,
    `{2, 3}` rendent la cible `3` paire du pivot **et** des deux ailes. -/
def xyzWingScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {0, 3}, {1, 3}, {2, 3}, {0, 5}, {1, 5}, {2, 5},
    {1, 4}, {2, 6}}

/-- L'état du témoin XYZ-Wing : `4` porte `1`, `5` porte `3`, `6` porte `0` ; les
    cases `0`, `1`, `2`, `3` sont libres. (Type de valeurs `Fin 4` : la case `5` porte
    la valeur `3`, hors de l'intervalle `{0, 1, 2}` des candidats du pivot.) -/
def xyzWingState : State (Fin 7) (Fin 4) := fun c =>
  if c = 4 then some 1 else if c = 5 then some 3 else if c = 6 then some 0 else none

/-- Le pivot `0` du témoin XYZ-Wing ne peut porter `3` : la case `5` (paire du pivot)
    porte `3`. -/
private theorem xyzWing_pivot_not_three (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 0 ≠ 3 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  exact peer_excludes_value xyzWingScopes σ hσ.1 5 0 3 (by decide) h5

/-- Le pivot du témoin XYZ-Wing porte `0`, `1` ou `2`. -/
private theorem xyzWing_pivot_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) :
    σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
  have hne : σ 0 ≠ 3 := xyzWing_pivot_not_three σ hσ
  have hN : (σ 0 : ℕ) < 4 := (σ 0).isLt
  have hneN : (σ 0 : ℕ) ≠ 3 := by
    intro h
    apply hne
    exact Fin.ext h
  have hgoalN : (σ 0 : ℕ) = 0 ∨ (σ 0 : ℕ) = 1 ∨ (σ 0 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h => cases h with
    | inl h1 => exact Or.inr (Or.inl (Fin.ext h1))
    | inr h2 => exact Or.inr (Or.inr (Fin.ext h2))

/-- La première aile `1` du témoin XYZ-Wing porte `0` ou `2` : la case `5` porte `3`
    et la case `4` porte `1`, toutes deux paires de `1`. -/
private theorem xyzWing_wing₁_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 1 = 0 ∨ σ 1 = 2 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  have hne3 : σ 1 ≠ 3 := peer_excludes_value xyzWingScopes σ hσ.1 5 1 3 (by decide) h5
  have h4 : σ 4 = 1 := hσ.2 4 1 (by simp [xyzWingState])
  have hne1 : σ 1 ≠ 1 := peer_excludes_value xyzWingScopes σ hσ.1 4 1 1 (by decide) h4
  have hN : (σ 1 : ℕ) < 4 := (σ 1).isLt
  have hne1N : (σ 1 : ℕ) ≠ 1 := by
    intro h
    apply hne1
    exact Fin.ext h
  have hne3N : (σ 1 : ℕ) ≠ 3 := by
    intro h
    apply hne3
    exact Fin.ext h
  have hgoalN : (σ 1 : ℕ) = 0 ∨ (σ 1 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h0 => exact Or.inl (Fin.ext h0)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- La seconde aile `2` du témoin XYZ-Wing porte `1` ou `2` : la case `5` porte `3`
    et la case `6` porte `0`, toutes deux paires de `2`. -/
private theorem xyzWing_wing₂_vals (σ : Solution (Fin 7) (Fin 4))
    (hσ : State.Compatible xyzWingScopes xyzWingState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h5 : σ 5 = 3 := hσ.2 5 3 (by simp [xyzWingState])
  have hne3 : σ 2 ≠ 3 := peer_excludes_value xyzWingScopes σ hσ.1 5 2 3 (by decide) h5
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyzWingState])
  have hne0 : σ 2 ≠ 0 := peer_excludes_value xyzWingScopes σ hσ.1 6 2 0 (by decide) h6
  have hN : (σ 2 : ℕ) < 4 := (σ 2).isLt
  have hne0N : (σ 2 : ℕ) ≠ 0 := by
    intro h
    apply hne0
    exact Fin.ext h
  have hne3N : (σ 2 : ℕ) ≠ 3 := by
    intro h
    apply hne3
    exact Fin.ext h
  have hgoalN : (σ 2 : ℕ) = 1 ∨ (σ 2 : ℕ) = 2 := by
    omega
  cases hgoalN with
  | inl h1 => exact Or.inl (Fin.ext h1)
  | inr h2 => exact Or.inr (Fin.ext h2)

/-- La cible `3` du témoin XYZ-Wing est libre et `2` y est encore candidate : ses
    seules paires sont les cases `0`, `1` et `2`, toutes deux libres. -/
private theorem xyzWing_target_candidate :
    State.Candidate xyzWingScopes xyzWingState 3 2 := by
  refine ⟨by simp [xyzWingState], ?_⟩
  intro c' hpeer
  have hc' : c' = 0 ∨ c' = 1 ∨ c' = 2 := by
    fin_cases c'
    · exact Or.inl rfl                              -- c' = 0
    · exact Or.inr (Or.inl rfl)                     -- c' = 1
    · exact Or.inr (Or.inr rfl)                     -- c' = 2
    · exfalso; exact absurd hpeer (by decide)       -- c' = 3
    · exfalso; exact absurd hpeer (by decide)       -- c' = 4
    · exfalso; exact absurd hpeer (by decide)       -- c' = 5
    · exfalso; exact absurd hpeer (by decide)       -- c' = 6
  rcases hc' with rfl | rfl | rfl <;> simp [xyzWingState]

/-- Le motif XYZ-Wing du témoin, avec `x = 0`, `y = 1`, `z = 2`. -/
theorem xyzWingWing : XYZWing xyzWingScopes xyzWingState 0 1 2 0 1 2 where
  pivot_peer_wing₁ := by decide
  pivot_peer_wing₂ := by decide
  values_distinct := ⟨by decide, by decide, by decide⟩
  pivot_vals := xyzWing_pivot_vals
  wing₁_vals := xyzWing_wing₁_vals
  wing₂_vals := xyzWing_wing₂_vals

/-- Le motif XYZ-Wing du témoin justifie de retirer `2` de la case `3`, où `2` est
    encore candidate. -/
theorem witness_xyz_wing_fires :
    (candidateBoard xyzWingScopes xyzWingState).cands 3 2 ∧
      Justified xyzWingScopes (candidateBoard xyzWingScopes xyzWingState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyzWing_target_candidate, ?_⟩
  apply xyz_wing_elim_justified xyzWingWing 3 (by decide) (by decide) (by decide)

/-- **Contre-exemple XYZ.** Si la cible ne voit **pas** le pivot (ici, on retire la
    portée `{0, 3}`), l'élimination de `z` n'est plus justifiée : il existe une
    solution compatible qui porte `z` en `t`. -/
def xyzWingCounterScopes : Scopes (Fin 7) :=
  {({0, 1, 2} : Finset (Fin 7)), {1, 3}, {2, 3}, {0, 5}, {1, 5}, {2, 5}, {1, 4},
    {2, 6}}

/-- Une solution compatible avec l'état du témoin (portées sans `{0, 3}`) qui porte
    `z = 2` en `t = 3`. -/
def xyzWingCounterSolution : Solution (Fin 7) (Fin 4) := fun c =>
  if c = 0 then 2 else if c = 1 then 0 else if c = 2 then 1 else
    if c = 3 then 2 else if c = 4 then 1 else if c = 5 then 3 else 0

/-- La solution du contre-exemple XYZ est compatible sur les portées réduites. -/
private theorem xyzWingCounterSolution_compatible :
    State.Compatible xyzWingCounterScopes xyzWingState xyzWingCounterSolution := by
  constructor
  · intro s hs
    simp only [xyzWingCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xyzWingCounterSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xyzWingState, xyzWingCounterSolution]

/-- Sur les portées réduites, l'élimination de `2` en `3` n'est **pas** justifiée
    (la solution du contre-exemple la viole). -/
theorem counterexample_xyz_wing_target_blind_to_pivot :
    ¬ Justified xyzWingCounterScopes
        (candidateBoard xyzWingCounterScopes xyzWingState) (Effect.elim 3 2) := by
  intro h
  have hcompat : State.Compatible xyzWingCounterScopes xyzWingState xyzWingCounterSolution :=
    xyzWingCounterSolution_compatible
  have hboard : Board.Compatible xyzWingCounterScopes
      (candidateBoard xyzWingCounterScopes xyzWingState) xyzWingCounterSolution :=
    (compatible_candidateBoard_iff xyzWingCounterScopes xyzWingState
      xyzWingCounterSolution).mpr hcompat
  have hz : xyzWingCounterSolution 3 = 2 := by simp [xyzWingCounterSolution]
  cases h with
  | elim helim =>
      -- branche `elim` : `helim : ∀ σ, Compatible → σ 3 ≠ 2`, violée par le
      -- contre-exemple (qui porte `2` en `3`). La branche `place` est refermée
      -- automatiquement (`Effect.place _ _ = Effect.elim 3 2` est impossible).
      exact helim xyzWingCounterSolution hboard hz
