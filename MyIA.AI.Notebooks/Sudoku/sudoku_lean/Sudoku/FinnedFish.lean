import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Certificate
import Sudoku.HiddenSets

namespace Sudoku

variable {ι V : Type*}

/-- La prémisse commune aux poissons à ailerons : des bases deux à deux disjointes,
    autant de couvertures que de bases, les positions de `v` dans les bases, et les
    ailerons — les positions qui n'appartiennent à aucune couverture. Contrairement
    au fish ordinaire, les positions ne sont pas confinées dans les couvertures :
    les ailerons restent possibles, mais tous sont dans un même bloc. La présence
    de la valeur dans les bases est une prémisse séparée. -/
structure FinnedFish (scopes : Scopes ι) (st : State ι V) (v : V) where
  base : Finset (Finset ι)
  base_mem : ∀ r ∈ base, r ∈ scopes
  base_disjoint : ∀ a ∈ base, ∀ b ∈ base, a ≠ b → Disjoint a b
  cover : Finset (Finset ι)
  cover_mem : ∀ u ∈ cover, u ∈ scopes
  card_eq : base.card = cover.card
  spots : Finset ι
  spots_iff : ∀ r ∈ base, ∀ c ∈ r, c ∈ spots ↔ State.Candidate scopes st c v
  nonempty : ∀ r ∈ base, ∃ c ∈ r, c ∈ spots
  fins : Finset ι
  fins_iff : ∀ c, c ∈ fins ↔ c ∈ spots ∧ ∀ u ∈ cover, c ∉ u
  block : Finset ι
  block_mem : block ∈ scopes
  fins_mem : ∀ f ∈ fins, f ∈ block

/-- Dans une solution compatible, la case qui porte `v` dans une base est une
    position de cette base. Si elle était fixée, toutes les positions candidates
    de la base seraient exclues. -/
theorem FinnedFish.cell_of {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) {a : Finset ι} (ha : a ∈ F.base)
    (hpresent : ∃ c ∈ a, σ c = v) :
    ∃ c ∈ a, c ∈ F.spots ∧ σ c = v := by
  obtain ⟨c, hca, hcv⟩ := hpresent
  have hfree : st c = none := by
    cases hst : st c with
    | none => rfl
    | some w =>
        exfalso
        have hw : w = v := (hσ.2 c w hst).symm.trans hcv
        have hstv : st c = some v := by rw [hst, hw]
        obtain ⟨d, hd⟩ := F.nonempty a ha
        have hdspot : d ∈ F.spots := hd.2
        have hdcan : State.Candidate scopes st d v :=
          (F.spots_iff a ha d hd.1).mp hdspot
        by_cases hdc : d = c
        · rw [hdc] at hdcan
          have hnone : st c = none := hdcan.1
          rw [hstv] at hnone
          exact absurd hnone (by simp)
        · exact hdcan.2 c ⟨hdc, a, F.base_mem a ha, hd.1, hca⟩ hstv
  have hcand : State.Candidate scopes st c v := by
    rw [← hcv]
    exact State.candidate_of_compatible hσ hfree
  exact ⟨c, hca, (F.spots_iff a ha c hca).mpr hcand, hcv⟩

/-- **La règle.** Une case d'une couverture, dans le bloc des ailerons, qui n'est
    pas une position, ne peut pas porter `v`. Si un aileron porte `v`, l'injectivité
    sur le bloc l'exclut de la cible. Sinon, chaque base place `v` dans une position
    d'une couverture, les placements sont distincts, et le principe des tiroirs
    remplit chaque couverture : la couverture de la cible porte déjà `v` à une
    position, l'injectivité sur la couverture exclut la cible. -/
theorem finned_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  classical
  apply Justified.elim
  intro σ hσ
  intro hval
  let placement (a : Finset ι) (ha : a ∈ F.base) :=
    F.cell_of σ hσ.1 ha (hpresent σ hσ.1 a ha)
  let cell (a : Finset ι) (ha : a ∈ F.base) := Classical.choose (placement a ha)
  have hcell (a : Finset ι) (ha : a ∈ F.base) :
      cell a ha ∈ a ∧ cell a ha ∈ F.spots ∧ σ (cell a ha) = v :=
    Classical.choose_spec (placement a ha)
  by_cases hfin : ∃ f ∈ F.fins, σ f = v
  · obtain ⟨f, hf, hfv⟩ := hfin
    have hfnocover : ∀ w ∈ F.cover, f ∉ w := ((F.fins_iff f).mp hf).2
    have hne : f ≠ c' := fun heq => hfnocover u hu (heq ▸ hc'u)
    exact hne (hσ.1.1 F.block F.block_mem (F.fins_mem f hf) hc'block
      (hfv.trans hval.symm))
  · push_neg at hfin
    have hexists (a : Finset ι) (ha : a ∈ F.base) : ∃ w ∈ F.cover, cell a ha ∈ w := by
      have hnc : cell a ha ∉ F.fins :=
        fun hfin' => hfin _ hfin' (hcell a ha).2.2
      by_contra hno
      push_neg at hno
      exact hnc ((F.fins_iff _).mpr ⟨(hcell a ha).2.1, hno⟩)
    let cover (a : Finset ι) : Finset ι :=
      if ha : a ∈ F.base then Classical.choose (hexists a ha) else ∅
    have hcover (a : Finset ι) (ha : a ∈ F.base) :
        cover a ∈ F.cover ∧ cell a ha ∈ cover a := by
      simpa only [cover, dif_pos ha] using Classical.choose_spec (hexists a ha)
    have hinj : Set.InjOn cover (↑F.base : Set (Finset ι)) := by
      intro a ha b hb hab
      change a ∈ F.base at ha
      change b ∈ F.base at hb
      have hbcover : cell b hb ∈ cover a := hab.symm ▸ (hcover b hb).2
      have heq : cell a ha = cell b hb :=
        hσ.1.1 (cover a) (F.cover_mem _ (hcover a ha).1) (hcover a ha).2 hbcover
          ((hcell a ha).2.2.trans (hcell b hb).2.2.symm)
      by_contra hne
      exact (Finset.disjoint_left.mp (F.base_disjoint a ha b hb hne))
        (hcell a ha).1 (heq.symm ▸ (hcell b hb).1)
    have hsub : F.base.image cover ⊆ F.cover := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      exact (hcover a ha).1
    have hcard : (F.base.image cover).card = F.cover.card :=
      (Finset.card_image_of_injOn hinj).trans F.card_eq
    have himage : F.base.image cover = F.cover :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hu' : u ∈ F.base.image cover := himage.symm ▸ hu
    obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu'
    have hcu : cell a ha ∈ u := hau ▸ (hcover a ha).2
    have heq : cell a ha = c' :=
      hσ.1.1 u (F.cover_mem u hu) hcu hc'u ((hcell a ha).2.2.trans hval.symm)
    exact hc'not (heq ▸ (hcell a ha).2.1)

/-- Une élimination par poisson à ailerons préserve exactement les solutions
    compatibles. -/
theorem finned_preserves [DecidableEq ι] {scopes : Scopes ι} {st : State ι V}
    {v : V} (F : FinnedFish scopes st v) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (finned_elim_justified F hu hc'u hc'block hc'not hpresent)

/-- X-Wing à ailerons : deux bases et, par `FinnedFish.card_eq`, deux couvertures. -/
theorem finned_x_wing_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) (_horder : F.base.card = 2) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not hpresent

/-- Swordfish à ailerons : trois bases et trois couvertures. -/
theorem finned_swordfish_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) (_horder : F.base.card = 3) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not hpresent

/-- Sur le 9×9, chaque base est une pleine maison parmi les 27 portées :
    la géométrie fournit la présence. -/
theorem finned_elim_justified_nine (st : State (Fin 81) (Fin 9))
    {v : Fin 9} (F : FinnedFish Certificate.sudokuScopes st v)
    {c' : Fin 81} {u : Finset (Fin 81)} (hu : u ∈ F.cover) (hc'u : c' ∈ u)
    (hc'block : c' ∈ F.block) (hc'not : c' ∉ F.spots) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not (fun σ hσ a ha =>
    hidden_present_of_full_house a (F.base_mem a ha)
      (sudokuScopes_full_house a (F.base_mem a ha)) v σ hσ)

/-- Une case libre est candidate quand aucun indice ne fixe la valeur étudiée. -/
private theorem finned_candidate_of_no_clue {scopes : Scopes ι} {st : State ι V}
    {v : V} {c : ι} (hfree : st c = none) (hclue : ∀ d, st d ≠ some v) :
    State.Candidate scopes st c v := by
  refine ⟨hfree, ?_⟩
  intro d _
  exact hclue d

/-- Une solution compatible qui porte la valeur à la cible réfute l'élimination. -/
private theorem finned_not_justified_of_solution {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} {c : ι} {v : V} (hσ : State.Compatible scopes st σ)
    (hval : σ c = v) :
    ¬ Justified scopes (candidateBoard scopes st) (Effect.elim c v) := by
  intro h
  have hcompat := (compatible_candidateBoard_iff scopes st σ).mpr hσ
  cases h with
  | elim hf => exact hf σ hcompat hval

/-- Les deux bases pleines du témoin X-Wing à ailerons. -/
def finnedBases : Finset (Finset (Fin 9)) := {({0, 1, 2, 8} : Finset (Fin 9)), {3, 4, 5, 6}}

/-- Les deux couvertures du témoin ; la première contient la cible `7`. -/
def finnedCovers : Finset (Finset (Fin 9)) := {({0, 3, 7} : Finset (Fin 9)), {1, 4}}

/-- Les portées du témoin : bases, couvertures et le bloc des ailerons `{6, 7, 8}`. -/
def finnedScopes : Scopes (Fin 9) :=
  finnedBases ∪ finnedCovers ∪ {({6, 7, 8} : Finset (Fin 9))}

/-- Deux indices de valeur `3` laissent six positions pour `0`. -/
def finnedState : State (Fin 9) (Fin 4) := fun c =>
  if c = 2 ∨ c = 5 then some 3 else none

/-- Une solution du témoin : `0, 1, 3, 2, 0, 3, 1, 3, 2`. -/
def finnedSolution : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 ∨ c = 4 then 0 else if c = 1 ∨ c = 6 then 1 else if c = 3 ∨ c = 8 then 2
    else 3

set_option maxHeartbeats 1000000 in
/-- La solution du témoin respecte les portées et les indices. -/
theorem finned_compatible : State.Compatible finnedScopes finnedState finnedSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [finnedScopes, Finset.mem_union, finnedBases, finnedCovers,
      Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with ((rfl | rfl) | (rfl | rfl)) | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [finnedSolution]
  · intro c v hv
    fin_cases c <;> simp_all [finnedState, finnedSolution]

/-- Dans le témoin, toute case libre est candidate pour `0`. -/
private theorem finned_candidate {c : Fin 9} (hfree : finnedState c = none) :
    State.Candidate finnedScopes finnedState c 0 :=
  finned_candidate_of_no_clue hfree (by intro d; fin_cases d <;> decide)

set_option maxRecDepth 4096 in
/-- Le motif X-Wing à ailerons : positions `{0, 1, 8}` et `{3, 4, 6}`,
    ailerons `{8, 6}` dans le bloc `{6, 7, 8}`. -/
def finnedFish : FinnedFish finnedScopes finnedState 0 where
  base := finnedBases
  base_mem := fun _ ha => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha)))
  base_disjoint := by
    intro a ha b hb hne
    simp only [finnedBases, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  cover := finnedCovers
  cover_mem := fun _ hu => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hu)))
  card_eq := by decide
  spots := ({0, 1, 8, 3, 4, 6} : Finset (Fin 9))
  spots_iff := by
    intro r hr c hc
    simp only [finnedBases, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> fin_cases c <;> first
      | exact ⟨fun _ => finned_candidate rfl, fun _ => by decide⟩
      | exact ⟨fun h => absurd h (by decide), fun hcan => absurd hcan.1 (by decide)⟩
      | exact absurd hc (by decide)
  nonempty := by
    intro r hr
    simp only [finnedBases, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
  fins := ({8, 6} : Finset (Fin 9))
  fins_iff := by
    intro c
    fin_cases c <;> simp only [Finset.mem_insert, Finset.mem_singleton, finnedCovers] <;> decide
  block := ({6, 7, 8} : Finset (Fin 9))
  block_mem := by decide
  fins_mem := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> decide

/-- L'X-Wing à ailerons justifie de retirer `0` de la case `7`, où `0` est
    encore candidat. -/
theorem witness_finned_x_wing_fires :
    (candidateBoard finnedScopes finnedState).cands 7 0 ∧
      Justified finnedScopes (candidateBoard finnedScopes finnedState)
        (Effect.elim 7 0) := by
  refine ⟨Or.inr (finned_candidate rfl), ?_⟩
  apply finned_x_wing_elim_justified finnedFish (show finnedBases.card = 2 by decide)
    (u := ({0, 3, 7} : Finset (Fin 9)))
    (show ({0, 3, 7} : Finset (Fin 9)) ∈ finnedCovers by decide)
    (show (7 : Fin 9) ∈ ({0, 3, 7} : Finset (Fin 9)) by decide)
    (show (7 : Fin 9) ∈ ({6, 7, 8} : Finset (Fin 9)) by decide)
    (show (7 : Fin 9) ∉ ({0, 1, 8, 3, 4, 6} : Finset (Fin 9)) by decide)
  intro σ hσ a ha
  refine hidden_present_of_full_house a (finnedFish.base_mem a ha) ?_ 0 σ hσ
  have ha' : a ∈ finnedBases := ha
  simp only [finnedBases, Finset.mem_insert, Finset.mem_singleton] at ha'
  rcases ha' with rfl | rfl <;> decide

/-- L'état partagé des contre-exemples de cardinalité et d'ailerons :
    l'indice `2` à la case `2`. -/
def finnedCounterState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 2 else none

/-- La solution du contre-exemple d'aileron : `1, 0, 2, 0`. -/
def finnedCounterSolutionA : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 ∨ c = 3 then 0 else 2

/-- Les portées du contre-exemple d'aileron : base, couverture et bloc `{3}`. -/
def finnedCounterScopesA : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {3}}

/-- La solution d'aileron respecte les portées et l'indice. -/
theorem finnedCounterA_compatible :
    State.Compatible finnedCounterScopesA finnedCounterState finnedCounterSolutionA := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [finnedCounterScopesA, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [finnedCounterSolutionA]
  · intro c v hv
    fin_cases c <;> simp_all [finnedCounterState, finnedCounterSolutionA]

/-- Sans `fins_mem`, l'aileron `1` porte `0` dans une solution compatible et
    la cible `3` n'est pas éliminable : toutes les autres prémisses tiennent. -/
theorem counterexample_finned_without_fins_mem :
    let bases : Finset (Finset (Fin 4)) := {({0, 1, 2} : Finset (Fin 4))}
    let covers : Finset (Finset (Fin 4)) := {({0, 3} : Finset (Fin 4))}
    (∀ r ∈ bases, r ∈ finnedCounterScopesA) ∧ (∀ u ∈ covers, u ∈ finnedCounterScopesA) ∧
    (∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → Disjoint a b) ∧ bases.card = covers.card ∧
    (∀ r ∈ bases, ∀ c ∈ r, c ∈ ({0, 1} : Finset (Fin 4)) ↔
      State.Candidate finnedCounterScopesA finnedCounterState c 0) ∧
    (∀ r ∈ bases, (r ∩ ({0, 1} : Finset (Fin 4))).Nonempty) ∧
    (∀ c, c ∈ ({1} : Finset (Fin 4)) ↔ c ∈ ({0, 1} : Finset (Fin 4)) ∧
      ∀ u ∈ covers, c ∉ u) ∧
    (({3} : Finset (Fin 4)) ∈ finnedCounterScopesA) ∧
    ((1 : Fin 4) ∈ ({1} : Finset (Fin 4)) ∧ (1 : Fin 4) ∉ ({3} : Finset (Fin 4))) ∧
    (({0, 3} : Finset (Fin 4)) ∈ covers) ∧ ((3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4))) ∧
    ((3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) ∧
    (∀ σ : Solution (Fin 4) (Fin 3),
      State.Compatible finnedCounterScopesA finnedCounterState σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = 0) ∧
    ¬ Justified finnedCounterScopesA
      (candidateBoard finnedCounterScopesA finnedCounterState) (Effect.elim 3 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, by decide, ⟨by decide, by decide⟩,
    by decide, by decide, by decide, ?_,
    finned_not_justified_of_solution finnedCounterA_compatible (by decide)⟩
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    decide
  · intro u hu
    rw [Finset.mem_singleton.mp hu]
    decide
  · intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  · intro r hr c hc
    obtain rfl := Finset.mem_singleton.mp hr
    fin_cases c
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro hcan; exact absurd hcan.1 (by decide)
    · exact absurd hc (by decide)
  · intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨0, by decide⟩
  · intro c
    fin_cases c <;> decide
  · intro σ hσ a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ

/-- La solution du contre-exemple de cardinalité : `0, 1, 2, 0`. -/
def finnedCounterSolutionB : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 ∨ c = 3 then 0 else if c = 1 then 1 else 2

/-- Les portées du contre-exemple de cardinalité : une base, deux couvertures,
    le bloc `{3}`. -/
def finnedCounterScopesB : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), {0, 1}, {3}}

/-- La solution de cardinalité respecte les portées et l'indice. -/
theorem finnedCounterB_compatible :
    State.Compatible finnedCounterScopesB finnedCounterState finnedCounterSolutionB := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [finnedCounterScopesB, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [finnedCounterSolutionB]
  · intro c v hv
    fin_cases c <;> simp_all [finnedCounterState, finnedCounterSolutionB]

/-- Avec une couverture de trop, la base ne peut pas saturer les deux
    couvertures : la couverture `{3}` porte `0` à la cible `3`, hors des
    positions. Toutes les prémisses tiennent sauf `card_eq`. -/
theorem counterexample_finned_without_equal_card :
    let bases : Finset (Finset (Fin 4)) := {({0, 1, 2} : Finset (Fin 4))}
    let covers : Finset (Finset (Fin 4)) := {({0, 1} : Finset (Fin 4)), {3}}
    (∀ r ∈ bases, r ∈ finnedCounterScopesB) ∧ (∀ u ∈ covers, u ∈ finnedCounterScopesB) ∧
    (∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → Disjoint a b) ∧ bases.card ≠ covers.card ∧
    (∀ r ∈ bases, ∀ c ∈ r, c ∈ ({0, 1} : Finset (Fin 4)) ↔
      State.Candidate finnedCounterScopesB finnedCounterState c 0) ∧
    (∀ r ∈ bases, (r ∩ ({0, 1} : Finset (Fin 4))).Nonempty) ∧
    (∀ c, c ∈ (∅ : Finset (Fin 4)) ↔ c ∈ ({0, 1} : Finset (Fin 4)) ∧
      ∀ u ∈ covers, c ∉ u) ∧
    (∀ f ∈ (∅ : Finset (Fin 4)), f ∈ ({3} : Finset (Fin 4))) ∧
    (({3} : Finset (Fin 4)) ∈ finnedCounterScopesB) ∧
    (({3} : Finset (Fin 4)) ∈ covers) ∧ ((3 : Fin 4) ∈ ({3} : Finset (Fin 4))) ∧
    ((3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) ∧
    (∀ σ : Solution (Fin 4) (Fin 3),
      State.Compatible finnedCounterScopesB finnedCounterState σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = 0) ∧
    ¬ Justified finnedCounterScopesB
      (candidateBoard finnedCounterScopesB finnedCounterState) (Effect.elim 3 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, ?_, by decide, by decide, ?_,
    finned_not_justified_of_solution finnedCounterB_compatible (by decide)⟩
  · intro r hr
    rw [Finset.mem_singleton.mp hr]
    decide
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> decide
  · intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  · intro r hr c hc
    obtain rfl := Finset.mem_singleton.mp hr
    fin_cases c
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro hcan; exact absurd hcan.1 (by decide)
    · exact absurd hc (by decide)
  · intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨0, by decide⟩
  · intro c
    fin_cases c <;> decide
  · intro f hf
    exact absurd hf (by simp)
  · decide
  · intro σ hσ a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ

/-- Une solution qui porte `0` à l'aileron `8` du témoin : `1, 2, 3, 2, 0, 3, 1, 3, 0`. -/
def finnedCounterSolutionFin : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 then 1 else if c = 1 ∨ c = 3 then 2 else if c = 4 ∨ c = 8 then 0
    else if c = 6 then 1 else 3

set_option maxHeartbeats 1000000 in
/-- La solution d'aileron respecte les portées et les indices du témoin. -/
theorem finnedCounterFin_compatible :
    State.Compatible finnedScopes finnedState finnedCounterSolutionFin := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [finnedScopes, Finset.mem_union, finnedBases, finnedCovers,
      Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with ((rfl | rfl) | (rfl | rfl)) | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [finnedCounterSolutionFin]
  · intro c v hv
    fin_cases c <;> simp_all [finnedState, finnedCounterSolutionFin]

/-- La cible `8` est un aileron : c'est une position, et `fins_iff` la met hors de
    toute couverture. Une telle cible casse donc toujours deux prémisses à la fois,
    et l'élimination n'y est pas justifiée. -/
theorem counterexample_finned_target_is_fin :
    ((8 : Fin 9) ∈ finnedFish.fins) ∧ ((8 : Fin 9) ∈ finnedFish.spots) ∧
      ¬ Justified finnedScopes (candidateBoard finnedScopes finnedState)
        (Effect.elim 8 0) :=
  ⟨show (8 : Fin 9) ∈ ({8, 6} : Finset (Fin 9)) by decide,
    show (8 : Fin 9) ∈ ({0, 1, 8, 3, 4, 6} : Finset (Fin 9)) by decide,
    finned_not_justified_of_solution finnedCounterFin_compatible (by decide)⟩

/-- Un petit poisson à aileron sur les portées du premier contre-exemple : la base
    `{0, 1, 2}` sert aussi de bloc, et l'aileron `1` y est. Le poisson est complet ;
    seule la cible choisie peut casser une prémisse de la règle. -/
def finnedSmallFish :
    FinnedFish finnedCounterScopesA finnedCounterState (0 : Fin 3) where
  base := {({0, 1, 2} : Finset (Fin 4))}
  base_mem := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    decide
  base_disjoint := by
    intro a ha b hb hne
    exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  cover := {({0, 3} : Finset (Fin 4))}
  cover_mem := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    decide
  card_eq := by decide
  spots := {0, 1}
  spots_iff := by
    intro r hr c hc
    obtain rfl := Finset.mem_singleton.mp hr
    fin_cases c
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · exact ⟨fun _ => finned_candidate_of_no_clue rfl (by intro d; fin_cases d <;> decide),
        fun _ => by decide⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro hcan; exact absurd hcan.1 (by decide)
    · exact absurd hc (by decide)
  nonempty := by
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨0, by decide, by decide⟩
  fins := {1}
  fins_iff := by
    intro c
    fin_cases c <;> decide
  block := {0, 1, 2}
  block_mem := by decide
  fins_mem := by
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    decide

/-- La base du petit poisson est pleine : la prémisse de présence tient. -/
theorem finnedSmallFish_present :
    ∀ σ : Solution (Fin 4) (Fin 3),
      State.Compatible finnedCounterScopesA finnedCounterState σ →
      ∀ a ∈ finnedSmallFish.base, ∃ c ∈ a, σ c = 0 := by
  intro σ hσ a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ

/-- La solution qui porte `0` à la position `0` : `0, 1, 2, 1`. -/
def finnedCounterSolutionSpot : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 2 then 2 else 1

/-- Cette solution respecte les portées et l'indice. -/
theorem finnedCounterSpot_compatible :
    State.Compatible finnedCounterScopesA finnedCounterState finnedCounterSolutionSpot := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [finnedCounterScopesA, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [finnedCounterSolutionSpot]
  · intro c v hv
    fin_cases c <;> simp_all [finnedCounterState, finnedCounterSolutionSpot]

/-- La cible `0` est dans la couverture et dans le bloc, mais c'est une position :
    une solution compatible y porte `0`. Seule la prémisse « la cible n'est pas une
    position » est cassée. -/
theorem counterexample_finned_target_is_spot :
    (({0, 3} : Finset (Fin 4)) ∈ finnedSmallFish.cover) ∧
      ((0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4))) ∧
      ((0 : Fin 4) ∈ finnedSmallFish.block) ∧
      ((0 : Fin 4) ∈ finnedSmallFish.spots) ∧
      ¬ Justified finnedCounterScopesA
        (candidateBoard finnedCounterScopesA finnedCounterState) (Effect.elim 0 0) :=
  ⟨show (({0, 3} : Finset (Fin 4)) ∈ ({({0, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))))
      by decide,
    by decide,
    show (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) by decide,
    show (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) by decide,
    finned_not_justified_of_solution finnedCounterSpot_compatible (by decide)⟩

/-- La cible `3` est dans la couverture et n'est pas une position, mais elle est hors
    du bloc : l'injectivité ne la lie plus à l'aileron `1`, qui porte `0`. Seule la
    prémisse du bloc est cassée. -/
theorem counterexample_finned_target_outside_block :
    (({0, 3} : Finset (Fin 4)) ∈ finnedSmallFish.cover) ∧
      ((3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4))) ∧
      ((3 : Fin 4) ∉ finnedSmallFish.block) ∧
      ((3 : Fin 4) ∉ finnedSmallFish.spots) ∧
      ¬ Justified finnedCounterScopesA
        (candidateBoard finnedCounterScopesA finnedCounterState) (Effect.elim 3 0) :=
  ⟨show (({0, 3} : Finset (Fin 4)) ∈ ({({0, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))))
      by decide,
    by decide,
    show (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) by decide,
    show (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) by decide,
    finned_not_justified_of_solution finnedCounterA_compatible (by decide)⟩

end Sudoku


