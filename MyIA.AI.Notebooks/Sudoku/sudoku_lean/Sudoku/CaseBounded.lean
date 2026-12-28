import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Propagation
import Sudoku.Chains
import Sudoku.Wings

/-!
# Sudoku.CaseBounded — les règles à « cas borné » : XY-Chain, W-Wing, Empty Rectangle

Tranche **T5g** de #31021 (volet 4 de l'EPIC #26242, issue fille #35233), dans le
lake `sudoku_lean` de la série `Sudoku`. Le solveur Python (`inference_trace.py`,
règles `_xy_chain`, `_w_wing` et `_empty_rectangle`) élimine par **dichotomie** :
deux cas pour la première case de la chaîne, deux cas pour une valeur dans
l'unité d'un lien fort, ou pivot vrai / cible vraie. Contrairement aux chaînes
alternées de `Sudoku.Chains`, aucun de ces motifs n'exige d'induction sur une
longueur libre : chaque preuve est un raisonnement par cas borné.

## Cadrage honnête (G.3/G.9)

Comme pour `Sudoku.Wings`, les prémisses de valeur sont énoncées **au niveau des
solutions** (`∀ σ, State.Compatible → …`) : le plateau `candidateBoard` du
formalisme Lean est le plateau **initial**, il ne peut pas exprimer la grille de
travail (candidats restreints au fil de l'eau) du solveur Python. Les énoncés sont
donc plus faibles que les règles Python — ce qui suffit pour la soundness : une
règle plus faible élimine moins, donc ne peut pas être fausse.

## Témoins et contre-exemples

Chaque règle est livrée avec un **témoin** concret (le motif déclenche bien
l'élimination) et au moins un **contre-exemple** (la géométrie de la cible est
indispensable : si elle ne voit qu'un bout du motif, une solution compatible
porte la valeur en la cible). Les plateaux sont petits (`Fin 7` cases, `Fin 2` à
`Fin 3` valeurs) ; les vérifications finies sont déchargées par le calcul
(`decide`).
-/

namespace Sudoku

variable {ι V : Type*}

/-- La relation « paire » est symétrique. -/
theorem IsPeer.symm {scopes : Scopes ι} {c c' : ι} (h : IsPeer scopes c c') :
    IsPeer scopes c' c := by
  obtain ⟨hne, s, hs, hcs, hc's⟩ := h
  exact ⟨fun hEq => hne hEq.symm, s, hs, hc's, hcs⟩

/-! ## XY-Chain -/

/-- **Chaîne XY** sur la valeur `z`, de `start` à `c`, à valeur finale `v` : la
    première case porte `z` ou sa valeur suivante, et chaque maillon suivant est
    paire du précédent et porte la valeur du maillon précédent ou la sienne.
    `XYChain scopes st z start c v` dit : *si la case de départ ne porte pas `z`,
    alors `c` porte `v`*. La chaîne `start` seule (premier maillon) est le
    constructeur `start` ; chaque extension par une case bi-valeur paire est
    `extend`. -/
inductive XYChain (scopes : Scopes ι) (st : State ι V) (z : V) : ι → ι → V → Prop where
  | start {c : ι} {x : V}
      (hvals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ c = z ∨ σ c = x) :
      XYChain scopes st z c c x
  | extend {start c d : ι} {x y : V} (h : XYChain scopes st z start c x)
      (hpeer : IsPeer scopes c d)
      (hvals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ d = x ∨ σ d = y) :
      XYChain scopes st z start d y

/-- **Extrémité d'une chaîne XY.** Si la case de départ ne porte pas `z`, la
    chaîne propage la contrainte maillon par maillon (chaque maillon paire du
    précédent ne peut pas reprendre sa valeur, il prend la suivante) : la case
    d'arrivée porte la valeur finale. Preuve par induction sur la dérivation. -/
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

/-- **XY-Chain.** Une case qui voit **les deux extrémités** d'une chaîne XY
    fermée sur `z` (la case d'arrivée porte `z` quand la case de départ ne le
    porte pas) ne peut pas porter `z` : si la case de départ porte `z`, la cible
    la voit et ne peut pas le porter ; sinon l'arrivée porte `z` et la cible la
    voit. Le solveur Python restreint les cibles aux cases hors de la chaîne ; la
    soundness n'en a pas besoin. -/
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

/-- XY-Chain justifié : l'élimination de `z` en `t` est fondée sur le plateau de candidats. -/
theorem xy_chain_elim_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start last t : ι} (h : XYChain scopes st z start last z)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t last) :
    Justified scopes (candidateBoard scopes st) (Effect.elim t z) :=
  Justified.elim (fun σ hb =>
    xy_chain_elim h ht0 ht1 σ (compatible_candidateBoard_iff scopes st σ |>.mp hb))

/-- Une élimination par XY-Chain préserve **exactement** l'ensemble des solutions compatibles. -/
theorem xy_chain_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {z : V}
    {start last t : ι} (h : XYChain scopes st z start last z)
    (ht0 : IsPeer scopes t start) (ht1 : IsPeer scopes t last) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t z))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (xy_chain_elim_justified h ht0 ht1)

/-! ## W-Wing -/

/-- Le motif **W-Wing** : deux ailes `w₁`, `w₂` portant la même paire `{x, y}`,
    et une unité de lien fort dont les deux positions `a`, `b` portent `x` dans
    au moins l'un des cas. Les prémisses sont énoncées au niveau des solutions
    compatibles, pas au niveau du plateau initial (cadrage G.3/G.9). -/
structure WWing (scopes : Scopes ι) (st : State ι V)
    (w₁ w₂ a b : ι) (x y : V) where
  /-- La première aile voit la première position de l'unité. -/
  wing₁_peer_a : IsPeer scopes w₁ a
  /-- La seconde aile voit la seconde position de l'unité. -/
  wing₂_peer_b : IsPeer scopes w₂ b
  /-- Les deux valeurs sont distinctes. -/
  values_distinct : x ≠ y
  /-- Dans toute solution compatible, la première aile porte `x` ou `y`. -/
  wing₁_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ w₁ = x ∨ σ w₁ = y
  /-- Dans toute solution compatible, la seconde aile porte `x` ou `y`. -/
  wing₂_vals : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ w₂ = x ∨ σ w₂ = y
  /-- Dans toute solution compatible, l'une des deux positions de l'unité porte `x`. -/
  unit : ∀ σ : Solution ι V, State.Compatible scopes st σ → σ a = x ∨ σ b = x

/-- **Soundness du W-Wing.** Si `t` est paire des deux ailes, alors aucune
    solution compatible ne porte `y` en `t` : dans le cas où `a` porte `x`,
    l'aile `w₁` (paire de `a`) ne peut pas porter `x`, elle porte donc `y`, et
    `t` (paire de `w₁`) ne peut pas porter `y` ; symétrique sur `b`. -/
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

/-- Une élimination par W-Wing préserve **exactement** l'ensemble des solutions compatibles. -/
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

/-- Le motif **Empty Rectangle** : les places d'une valeur `v` dans le bloc
    `block` sont confinées aux cellules `spots`, toutes sur `rowCells` ou sur
    `colCells` (forme en L). Un lien fort de `v` relie le **pivot** (sur
    `rowCells`) à la case `strong` ; la cible `t` voit `strong` et toutes les
    places de `colCells`. Les prémisses sont énoncées au niveau des solutions
    compatibles, pas au niveau du plateau initial (cadrage G.3/G.9). -/
structure EmptyRectangle (scopes : Scopes ι) (st : State ι V)
    (pivot strong t : ι) (v : V)
    (spots rowCells colCells block : Finset ι) where
  /-- Le lien fort du pivot vers `strong` sur la valeur `v`. -/
  strong_link : StrongLink scopes st v pivot strong
  /-- La cible voit la seconde extrémité du lien fort. -/
  strong_peer_t : IsPeer scopes strong t
  /-- Chaque place est sur la ligne ou sur la colonne du rectangle vide. -/
  spots_mem : ∀ c ∈ spots, c ∈ rowCells ∨ c ∈ colCells
  /-- Le pivot voit chaque place de la ligne. -/
  pivot_peer_row : ∀ c ∈ spots, c ∈ rowCells → IsPeer scopes pivot c
  /-- La cible voit chaque place de la colonne. -/
  t_peer_col : ∀ c ∈ spots, c ∈ colCells → IsPeer scopes t c
  /-- La valeur `v` est présente dans le bloc. -/
  present : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ block, σ c = v
  /-- Toute cellule du bloc portant `v` est une place. -/
  confine : ∀ (σ : Solution ι V), State.Compatible scopes st σ →
    ∀ c ∈ block, σ c = v → c ∈ spots

/-- **Soundness de l'Empty Rectangle.** La cible `t` ne peut pas porter `v` :
    si elle la portait, `strong` (paire de `t`) ne la porterait pas, donc le
    pivot la porterait (lien fort) ; le pivot écarte `v` de toutes les places de
    la ligne et `t` de toutes les places de la colonne, donc aucune place ne
    porte `v` — contradiction avec la présence de `v` dans le bloc. -/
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

/-- Une élimination par Empty Rectangle préserve **exactement** l'ensemble des solutions compatibles. -/
theorem empty_rectangle_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {v : V}
    {pivot strong t : ι} {spots rowCells colCells block : Finset ι}
    (E : EmptyRectangle scopes st pivot strong t v spots rowCells colCells block) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim t v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (empty_rectangle_elim_justified E)

/-! ## Témoins et contre-exemples -/

/-- Tricho­mie sur `Fin 3` : toute valeur est `0`, `1` ou `2`. -/
private theorem fin3_cases {a : Fin 3} : a = 0 ∨ a = 1 ∨ a = 2 := by
  have hN : (a : ℕ) < 3 := a.isLt
  have h : (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Si `a ≠ 1`, alors `a = 0 ∨ a = 2` (sur `Fin 3`). -/
private theorem fin3_ne_one {a : Fin 3} (h : a ≠ 1) : a = 0 ∨ a = 2 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact Or.inl h0
  · exact absurd h1 h
  · exact Or.inr h2

/-- Si `a ≠ 2`, alors `a = 0 ∨ a = 1` (sur `Fin 3`). -/
private theorem fin3_ne_two {a : Fin 3} (h : a ≠ 2) : a = 0 ∨ a = 1 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr h1
  · exact absurd h2 h

/-- Si `a ≠ 0`, alors `a = 1 ∨ a = 2` (sur `Fin 3`). -/
private theorem fin3_ne_zero {a : Fin 3} (h : a ≠ 0) : a = 1 ∨ a = 2 := by
  rcases fin3_cases with h0 | h1 | h2
  · exact absurd h0 h
  · exact Or.inl h1
  · exact Or.inr h2

/-! ### Témoin XY-Chain -/

/-- Les portées du témoin XY-Chain (cases `0` à `6`, valeurs `0` à `2`). La chaîne
    `0 → 1 → 2` est fermée sur `z = 2` ; la cible `3` voit les deux extrémités.
    Les portées `{0, 5}`, `{1, 4}`, `{2, 6}` portent les indices `1`, `2`, `0`
    qui bornent chaque maillon à sa paire. -/
def xyChainScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 3}, {2, 3}, {0, 5}, {1, 4}, {2, 6}}

/-- L'état du témoin XY-Chain : la case `4` porte `2`, la case `5` porte `1`, la
    case `6` porte `0` ; les cases `0`, `1`, `2`, `3` sont libres. -/
def xyChainState : State (Fin 7) (Fin 3) := fun c =>
  if c = 4 then some 2 else if c = 5 then some 1 else if c = 6 then some 0 else none

/-- La première case `0` du témoin porte `2` ou `0` (la case `5` porte `1` et est
    paire de `0`). -/
private theorem xyChain_first_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 0 = 2 ∨ σ 0 = 0 := by
  have h5 : σ 5 = 1 := hσ.2 5 1 (by simp [xyChainState])
  have hne : σ 0 ≠ 1 :=
    peer_excludes_value xyChainScopes σ hσ.1 5 0 1 (by decide) h5
  rcases fin3_ne_one hne with h0 | h2
  · exact Or.inr h0
  · exact Or.inl h2

/-- Le second maillon `1` du témoin porte `0` ou `1` (la case `4` porte `2` et est
    paire de `1`). -/
private theorem xyChain_second_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 1 = 0 ∨ σ 1 = 1 := by
  have h4 : σ 4 = 2 := hσ.2 4 2 (by simp [xyChainState])
  have hne : σ 1 ≠ 2 :=
    peer_excludes_value xyChainScopes σ hσ.1 4 1 2 (by decide) h4
  exact fin3_ne_two hne

/-- La dernière case `2` du témoin porte `1` ou `2` (la case `6` porte `0` et est
    paire de `2`). -/
private theorem xyChain_last_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible xyChainScopes xyChainState σ) : σ 2 = 1 ∨ σ 2 = 2 := by
  have h6 : σ 6 = 0 := hσ.2 6 0 (by simp [xyChainState])
  have hne : σ 2 ≠ 0 :=
    peer_excludes_value xyChainScopes σ hσ.1 6 2 0 (by decide) h6
  exact fin3_ne_zero hne

/-- La chaîne XY du témoin, fermée sur `z = 2`. -/
theorem xyChainWitness : XYChain xyChainScopes xyChainState 2 0 2 2 :=
  XYChain.extend (XYChain.extend (XYChain.start xyChain_first_vals)
    (by decide) xyChain_second_vals) (by decide) xyChain_last_vals

/-- La cible `3` du témoin est libre et `2` y est encore candidate : ses seules
    paires sont les cases `0` et `2`, toutes deux libres. -/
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

/-- Le motif XY-Chain du témoin justifie de retirer `2` de la case `3`, où `2` est
    encore candidate. -/
theorem witness_xy_chain_fires :
    (candidateBoard xyChainScopes xyChainState).cands 3 2 ∧
      Justified xyChainScopes (candidateBoard xyChainScopes xyChainState) (Effect.elim 3 2) := by
  refine ⟨Or.inr xyChain_target_candidate, ?_⟩
  apply xy_chain_elim_justified xyChainWitness (by decide) (by decide)

/-- **Contre-exemple XY-Chain.** Si la cible ne voit que la première extrémité
    (ici, on retire la portée `{2, 3}`), l'élimination de `z` n'est plus justifiée :
    il existe une solution compatible qui porte `2` en `3`. -/
def xyChainCounterScopes : Scopes (Fin 7) :=
  {({0, 1} : Finset (Fin 7)), {1, 2}, {0, 3}, {0, 5}, {1, 4}, {2, 6}}

/-- Une solution compatible avec l'état du témoin sur les portées réduites :
    `σ = (0, 1, 2, 2, 2, 1, 0)` — elle porte `2` (la valeur `z`) en `t = 3`. -/
def xyChainCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 1 ∨ c = 5 then 1 else
    if c = 2 ∨ c = 3 ∨ c = 4 then 2 else 0

/-- La solution du contre-exemple est compatible avec l'état sur les portées réduites. -/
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

/-- Sur les portées réduites, l'élimination de `2` en `3` n'est **pas** justifiée
    (la solution du contre-exemple la viole). -/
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

/-! ### Témoin W-Wing -/

/-- Les portées du témoin W-Wing (cases `0` à `6`, valeurs `0` à `2`). Les ailes
    `0` et `1` portent la paire `{0, 1}` ; l'unité `{2, 3}` porte `0` en l'une de
    ses deux positions. La cible `4` voit les deux ailes. Les indices `5` et `6`
    (tous deux `2`) bornent les ailes et les positions de l'unité. -/
def wWingScopes : Scopes (Fin 7) :=
  {({0, 2} : Finset (Fin 7)), {1, 3}, {0, 4}, {1, 4}, {0, 5}, {1, 5}, {2, 3},
    {2, 6}, {3, 6}}

/-- L'état du témoin W-Wing : les cases `5` et `6` portent `2` ; les autres sont
    libres. -/
def wWingState : State (Fin 7) (Fin 3) := fun c =>
  if c = 5 ∨ c = 6 then some 2 else none

/-- La première aile `0` du témoin porte `0` ou `1` (la case `5` porte `2` et est
    paire de `0`). -/
private theorem wWing_wing₁_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible wWingScopes wWingState σ) : σ 0 = 0 ∨ σ 0 = 1 := by
  have h5 : σ 5 = 2 := hσ.2 5 2 (by simp [wWingState])
  have hne : σ 0 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 5 0 2 (by decide) h5
  exact fin3_ne_two hne

/-- La seconde aile `1` du témoin porte `0` ou `1` (la case `5` porte `2` et est
    paire de `1`). -/
private theorem wWing_wing₂_vals (σ : Solution (Fin 7) (Fin 3))
    (hσ : State.Compatible wWingScopes wWingState σ) : σ 1 = 0 ∨ σ 1 = 1 := by
  have h5 : σ 5 = 2 := hσ.2 5 2 (by simp [wWingState])
  have hne : σ 1 ≠ 2 :=
    peer_excludes_value wWingScopes σ hσ.1 5 1 2 (by decide) h5
  exact fin3_ne_two hne

/-- L'une des deux positions `2`, `3` de l'unité porte `0` : toutes deux sont
    bornées à `{0, 1}` (la case `6` porte `2`) et elles sont paires. -/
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

/-- Le motif W-Wing du témoin, avec `x = 0`, `y = 1`. -/
theorem wWingWitness : WWing wWingScopes wWingState 0 1 2 3 0 1 where
  wing₁_peer_a := by decide
  wing₂_peer_b := by decide
  values_distinct := by decide
  wing₁_vals := wWing_wing₁_vals
  wing₂_vals := wWing_wing₂_vals
  unit := wWing_unit

/-- La cible `4` du témoin est libre et `1` y est encore candidate : ses seules
    paires sont les ailes `0` et `1`, toutes deux libres. -/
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

/-- Le motif W-Wing du témoin justifie de retirer `1` de la case `4`, où `1` est
    encore candidate. -/
theorem witness_w_wing_fires :
    (candidateBoard wWingScopes wWingState).cands 4 1 ∧
      Justified wWingScopes (candidateBoard wWingScopes wWingState) (Effect.elim 4 1) := by
  refine ⟨Or.inr wWing_target_candidate, ?_⟩
  apply w_wing_elim_justified wWingWitness 4 (by decide) (by decide)

/-- **Contre-exemple W-Wing.** Si la cible ne voit que la première aile (ici, on
    retire la portée `{1, 4}`), l'élimination de `y` n'est plus justifiée : il
    existe une solution compatible qui porte `1` en `4`. -/
def wWingCounterScopes : Scopes (Fin 7) :=
  {({0, 2} : Finset (Fin 7)), {1, 3}, {0, 4}, {0, 5}, {1, 5}, {2, 3},
    {2, 6}, {3, 6}}

/-- Une solution compatible avec l'état du témoin sur les portées réduites :
    `σ = (0, 1, 1, 0, 1, 2, 2)` — elle porte `1` (la valeur `y`) en `t = 4`. -/
def wWingCounterSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 ∨ c = 3 then 0 else if c = 1 ∨ c = 2 ∨ c = 4 then 1 else 2

/-- La solution du contre-exemple est compatible avec l'état sur les portées réduites. -/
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

/-- Sur les portées réduites, l'élimination de `1` en `4` n'est **pas** justifiée
    (la solution du contre-exemple la viole). -/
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

/-! ### Témoin Empty Rectangle -/

/-- Si `a ≠ 1`, `a ≠ 2` et `a ≠ 3` sur `Fin 4`, alors `a = 0`. -/
private theorem fin4_of_ne_123 {a : Fin 4} (h1 : a ≠ 1) (h2 : a ≠ 2) (h3 : a ≠ 3) :
    a = 0 := by
  have hN : (a : ℕ) < 4 := a.isLt
  have hn1 : (a : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
  have hn2 : (a : ℕ) ≠ 2 := fun h => h2 (Fin.ext h)
  have hn3 : (a : ℕ) ≠ 3 := fun h => h3 (Fin.ext h)
  have : (a : ℕ) = 0 := by omega
  exact Fin.ext this

/-- Les portées du témoin Empty Rectangle (cases `0` à `8`, valeurs `0` à `3`).
    Le bloc `{0, 1, 2, 3}` est une portée pleine maison (4 cases, 4 valeurs) :
    `v = 0` y est présent dans toute solution. Le pivot `4` voit les places
    `0` et `3` de la ligne ; la cible `6` voit les places `1` et `2` de la
    colonne et la case `5` du lien fort. Les cases `5`, `7`, `8` portent
    `1`, `2`, `3` : elles bornent le pivot à `0`. -/
def erScopes : Scopes (Fin 9) :=
  {({0, 1, 2, 3} : Finset (Fin 9)), ({0, 4} : Finset (Fin 9)),
    ({3, 4} : Finset (Fin 9)), ({1, 6} : Finset (Fin 9)),
    ({2, 6} : Finset (Fin 9)), ({4, 5} : Finset (Fin 9)),
    ({5, 6} : Finset (Fin 9)), ({4, 7} : Finset (Fin 9)),
    ({4, 8} : Finset (Fin 9))}

/-- L'état du témoin Empty Rectangle : la case `5` porte `1`, la case `7` porte
    `2`, la case `8` porte `3` ; les autres cases sont libres. -/
def erState : State (Fin 9) (Fin 4) := fun c =>
  if c = 5 then some 1 else if c = 7 then some 2 else if c = 8 then some 3 else none

/-- Le pivot `4` du témoin porte `0` : ses paires `5`, `7`, `8` portent `1`,
    `2`, `3`. -/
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

/-- Le lien fort du témoin : la portée `{4, 5}` ne porte pas de `0` fixé,
    ses seules candidates pour `0` sont `4` et `5`, et `0` y est présent. -/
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

/-- Le motif Empty Rectangle du témoin. -/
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

/-- La cible `6` du témoin est libre et `0` y est encore candidate : ses paires
    sont `1`, `2` (libres) et `5` (fixée à `1`, pas à `0`). -/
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

/-- Le motif Empty Rectangle du témoin justifie de retirer `0` de la case `6`,
    où `0` est encore candidate. -/
theorem witness_empty_rectangle_fires :
    (candidateBoard erScopes erState).cands 6 0 ∧
      Justified erScopes (candidateBoard erScopes erState) (Effect.elim 6 0) := by
  refine ⟨Or.inr er_target_candidate, ?_⟩
  exact empty_rectangle_elim_justified erWitness

/-- **Contre-exemple Empty Rectangle.** Si le pivot ne voit pas la place `0`
    de la ligne (ici, on retire la portée `{0, 4}`), l'élimination de `v` n'est
    plus justifiée : il existe une solution compatible qui porte `0` en `6`. -/
def erCounterScopes : Scopes (Fin 9) :=
  {({0, 1, 2, 3} : Finset (Fin 9)), ({3, 4} : Finset (Fin 9)),
    ({1, 6} : Finset (Fin 9)), ({2, 6} : Finset (Fin 9)),
    ({4, 5} : Finset (Fin 9)), ({5, 6} : Finset (Fin 9)),
    ({4, 7} : Finset (Fin 9)), ({4, 8} : Finset (Fin 9))}

/-- Une solution compatible avec l'état du témoin sur les portées réduites :
    `σ = (0, 1, 2, 3, 0, 1, 0, 2, 3)` — elle porte `0` (la valeur `v`) en `t = 6`. -/
def erCounterSolution : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 ∨ c = 4 ∨ c = 6 then 0 else if c = 1 ∨ c = 5 then 1 else
    if c = 2 ∨ c = 7 then 2 else 3

/-- La solution du contre-exemple est compatible avec l'état sur les portées réduites. -/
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

/-- Sur les portées réduites, l'élimination de `0` en `6` n'est **pas** justifiée
    (la solution du contre-exemple la viole). -/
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

end Sudoku
