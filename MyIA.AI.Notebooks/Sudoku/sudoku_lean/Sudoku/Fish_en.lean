import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Certificate_en
import Sudoku.HiddenSets_en

namespace Sudoku_en

variable {ι V : Type*}

/-- The common premise of ordinary fish: disjoint bases, as many covers as bases,
    and at least one candidate position in each base. Confinement rules out fins:
    no candidate position in a base may lie outside the union of the covers.
    The Python solver's detection bounds (2 to `n` positions per base) are not
    needed for the proof. Presence of the value in each base is a separate premise. -/
structure Fish (scopes : Scopes ι) (st : State ι V)
    (bases covers : Finset (Finset ι)) (v : V) where
  bases_mem : ∀ a ∈ bases, a ∈ scopes
  covers_mem : ∀ u ∈ covers, u ∈ scopes
  bases_disjoint : ∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → Disjoint a b
  card_eq : bases.card = covers.card
  confined : ∀ a ∈ bases, ∀ c ∈ a, State.Candidate scopes st c v →
    ∃ u ∈ covers, c ∈ u
  nonempty : ∀ a ∈ bases, ∃ c ∈ a, State.Candidate scopes st c v

/-- A fish spot is a candidate cell in one of its bases. -/
def Fish.IsSpot (scopes : Scopes ι) (st : State ι V) (bases : Finset (Finset ι))
    (v : V) (c : ι) : Prop :=
  ∃ a ∈ bases, c ∈ a ∧ State.Candidate scopes st c v

/-- In a compatible solution, the cell carrying `v` in a base is a spot of that
    base and lies in a cover. If the cell were fixed, all candidate positions
    in the base would be ruled out. -/
theorem Fish.cell_of {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ) {a : Finset ι} (ha : a ∈ bases)
    (hpresent : ∃ c ∈ a, σ c = v) :
    ∃ c ∈ a, State.Candidate scopes st c v ∧ σ c = v ∧ ∃ u ∈ covers, c ∈ u := by
  obtain ⟨c, hca, hcv⟩ := hpresent
  have hfree : st c = none := by
    cases hst : st c with
    | none => rfl
    | some w =>
        exfalso
        have hw : w = v := (hσ.2 c w hst).symm.trans hcv
        have hstv : st c = some v := by rw [hst, hw]
        obtain ⟨d, hda, hd⟩ := F.nonempty a ha
        by_cases hdc : d = c
        · rw [hdc] at hd
          have hnone : st c = none := hd.1
          rw [hstv] at hnone
          exact absurd hnone (by simp)
        · exact hd.2 c ⟨hdc, a, F.bases_mem a ha, hda, hca⟩ hstv
  have hcand : State.Candidate scopes st c v := by
    rw [← hcv]
    exact State.candidate_of_compatible hσ hfree
  exact ⟨c, hca, hcand, hcv, F.confined a ha c hca hcand⟩

/-- Pigeonhole principle: each of the `n` bases must place `v` in a candidate
    position, and these placements are distinct. Each placement belongs to a
    cover. No cover can contain two placements, by injectivity of the solution.
    Assigning each placement to a cover is therefore injective, and since there
    are `n` covers it is also surjective. Every cover contains `v` exactly once,
    at a fish spot, so removing `v` from any other cell of that cover is justified. -/
theorem fish_elim_justified {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (c' : ι) {u : Finset ι} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot scopes st bases v c')
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  classical
  apply Justified.elim
  intro σ hσ
  let placement (a : Finset ι) (ha : a ∈ bases) :=
    F.cell_of σ hσ.1 ha (hpresent σ hσ.1 a ha)
  let cell (a : Finset ι) (ha : a ∈ bases) := Classical.choose (placement a ha)
  have hcell (a : Finset ι) (ha : a ∈ bases) :
      cell a ha ∈ a ∧ State.Candidate scopes st (cell a ha) v ∧ σ (cell a ha) = v ∧
        ∃ w ∈ covers, cell a ha ∈ w :=
    Classical.choose_spec (placement a ha)
  let cover (a : Finset ι) : Finset ι :=
    if ha : a ∈ bases then Classical.choose (hcell a ha).2.2.2 else ∅
  have hcover (a : Finset ι) (ha : a ∈ bases) : cover a ∈ covers ∧ cell a ha ∈ cover a := by
    simpa only [cover, dif_pos ha] using Classical.choose_spec (hcell a ha).2.2.2
  have hinj : Set.InjOn cover (↑bases : Set (Finset ι)) := by
    intro a ha b hb hab
    change a ∈ bases at ha
    change b ∈ bases at hb
    have hbcover : cell b hb ∈ cover a := hab.symm ▸ (hcover b hb).2
    have heq : cell a ha = cell b hb :=
      hσ.1.1 (cover a) (F.covers_mem _ (hcover a ha).1) (hcover a ha).2 hbcover
        ((hcell a ha).2.2.1.trans (hcell b hb).2.2.1.symm)
    by_contra hne
    exact (Finset.disjoint_left.mp (F.bases_disjoint a ha b hb hne))
      (hcell a ha).1 (heq.symm ▸ (hcell b hb).1)
  have hsub : bases.image cover ⊆ covers := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (hcover a ha).1
  have hcard : (bases.image cover).card = covers.card :=
    (Finset.card_image_of_injOn hinj).trans F.card_eq
  have himage : bases.image cover = covers := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hu' : u ∈ bases.image cover := himage.symm ▸ hu
  obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu'
  have hcu : cell a ha ∈ u := hau ▸ (hcover a ha).2
  intro hval
  have heq : cell a ha = c' :=
    hσ.1.1 u (F.covers_mem u hu) hcu hc'u ((hcell a ha).2.2.1.trans hval.symm)
  have hspot : Fish.IsSpot scopes st bases v (cell a ha) :=
    ⟨a, ha, (hcell a ha).1, (hcell a ha).2.1⟩
  exact hc'not (heq ▸ hspot)

/-- A fish elimination preserves exactly the compatible solutions. -/
theorem fish_preserves [DecidableEq ι] {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (c' : ι) {u : Finset ι} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot scopes st bases v c')
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (fish_elim_justified F c' hu hc'u hc'not hpresent)

/-- X-Wing: two bases and, by `Fish.card_eq`, two covers. -/
theorem x_wing_elim_justified {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (_horder : bases.card = 2) (c' : ι) {u : Finset ι} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot scopes st bases v c')
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  fish_elim_justified F c' hu hc'u hc'not hpresent

/-- Swordfish: three bases and three covers. -/
theorem swordfish_elim_justified {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (_horder : bases.card = 3) (c' : ι) {u : Finset ι} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot scopes st bases v c')
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  fish_elim_justified F c' hu hc'u hc'not hpresent

/-- Jellyfish: four bases and four covers. -/
theorem jellyfish_elim_justified {scopes : Scopes ι} {st : State ι V}
    {bases covers : Finset (Finset ι)} {v : V} (F : Fish scopes st bases covers v)
    (_horder : bases.card = 4) (c' : ι) {u : Finset ι} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot scopes st bases v c')
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ bases, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  fish_elim_justified F c' hu hc'u hc'not hpresent

/-- On the 9×9 grid, each base is a full house among the 27 scopes: geometry
    supplies the presence premise. -/
theorem fish_elim_justified_nine (st : State (Fin 81) (Fin 9))
    {bases covers : Finset (Finset (Fin 81))} {v : Fin 9}
    (F : Fish Certificate.sudokuScopes st bases covers v)
    (c' : Fin 81) {u : Finset (Fin 81)} (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot Certificate.sudokuScopes st bases v c') :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c' v) :=
  fish_elim_justified F c' hu hc'u hc'not (fun σ hσ a ha =>
    hidden_present_of_full_house a (F.bases_mem a ha)
      (sudokuScopes_full_house a (F.bases_mem a ha)) v σ hσ)

/-- A free cell is a candidate when no clue fixes the value under study. -/
private theorem fish_candidate_of_no_clue {scopes : Scopes ι} {st : State ι V}
    {v : V} {c : ι} (hfree : st c = none) (hclue : ∀ d, st d ≠ some v) :
    State.Candidate scopes st c v := by
  refine ⟨hfree, ?_⟩
  intro d _
  exact hclue d

/-- A compatible solution carrying the value at the target refutes the elimination. -/
private theorem fish_not_justified_of_solution {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} {c : ι} {v : V} (hσ : State.Compatible scopes st σ)
    (hval : σ c = v) :
    ¬ Justified scopes (candidateBoard scopes st) (Effect.elim c v) := by
  intro h
  have hcompat := (compatible_candidateBoard_iff scopes st σ).mpr hσ
  cases h with
  | elim hf => exact hf σ hcompat hval

/-- The two full-house bases of the X-Wing witness. -/
def xWingBases : Finset (Finset (Fin 7)) := {({0, 1, 2} : Finset (Fin 7)), {3, 4, 5}}

/-- The two X-Wing covers; the first contains target `6`. -/
def xWingCovers : Finset (Finset (Fin 7)) := {({0, 3, 6} : Finset (Fin 7)), {1, 4}}

/-- The scopes of the X-Wing witness. -/
def xWingScopes : Scopes (Fin 7) := xWingBases ∪ xWingCovers

/-- Two clues with value `2` leave two positions for `0` in each base. -/
def xWingState : State (Fin 7) (Fin 3) := fun c =>
  if c = 2 ∨ c = 5 then some 2 else none

/-- A solution of the X-Wing witness: `0, 1, 2, 1, 0, 2, 2`. -/
def xWingSolution : Solution (Fin 7) (Fin 3) := fun c =>
  if c = 0 ∨ c = 4 then 0 else if c = 1 ∨ c = 3 then 1 else 2

/-- The X-Wing solution satisfies the scopes and clues. -/
theorem xWing_compatible : State.Compatible xWingScopes xWingState xWingSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [xWingScopes, Finset.mem_union, xWingBases, xWingCovers,
      Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (rfl | rfl) | (rfl | rfl)
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [xWingSolution]
  · intro c v hv
    fin_cases c <;> simp_all [xWingState, xWingSolution]

/-- In the X-Wing witness, every free cell is a candidate for `0`. -/
private theorem xWing_candidate {c : Fin 7} (hfree : xWingState c = none) :
    State.Candidate xWingScopes xWingState c 0 :=
  fish_candidate_of_no_clue hfree (by intro d; fin_cases d <;> decide)

/-- The X-Wing pattern with spots `{0, 1}` and `{3, 4}`. -/
def xWingFish : Fish xWingScopes xWingState xWingBases xWingCovers 0 where
  bases_mem := fun _ ha => Finset.mem_union.mpr (Or.inl ha)
  covers_mem := fun _ hu => Finset.mem_union.mpr (Or.inr hu)
  bases_disjoint := by
    intro a ha b hb hne
    simp only [xWingBases, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact (hne rfl).elim | decide
  card_eq := by decide
  confined := by
    intro a ha c hc hcan
    have hfree := hcan.1
    clear hcan
    simp only [xWingBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> fin_cases c <;>
      first
      | exact ⟨{0, 3, 6}, by decide, by decide⟩
      | exact ⟨{1, 4}, by decide, by decide⟩
      | simp_all [xWingState]
  nonempty := by
    intro a ha
    simp only [xWingBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by decide, xWing_candidate rfl⟩
    · exact ⟨3, by decide, xWing_candidate rfl⟩

/-- The X-Wing justifies removing `0` from cell `6`, where `0` is still a candidate. -/
theorem witness_x_wing_fires :
    (candidateBoard xWingScopes xWingState).cands 6 0 ∧
      Justified xWingScopes (candidateBoard xWingScopes xWingState) (Effect.elim 6 0) := by
  refine ⟨Or.inr (xWing_candidate rfl), ?_⟩
  apply x_wing_elim_justified xWingFish (by decide) 6
    (u := ({0, 3, 6} : Finset (Fin 7))) (by decide) (by decide)
  · rintro ⟨a, ha, h6, _⟩
    simp only [xWingBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> exact absurd h6 (by decide)
  · intro σ hσ a ha
    refine hidden_present_of_full_house a (xWingFish.bases_mem a ha) ?_ 0 σ hσ
    simp only [xWingBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide

/-- Cell `0` is an X-Wing spot and the witness solution carries `0` there:
    elimination is not justified at that cell. -/
theorem witness_fish_spot_not_justified :
    Fish.IsSpot xWingScopes xWingState xWingBases 0 0 ∧
      ¬ Justified xWingScopes (candidateBoard xWingScopes xWingState) (Effect.elim 0 0) :=
  ⟨⟨({0, 1, 2} : Finset (Fin 7)), by decide, by decide, xWing_candidate rfl⟩,
    fish_not_justified_of_solution xWing_compatible (by decide)⟩

/-- The three full-house bases of the Swordfish witness. -/
def swordfishBases : Finset (Finset (Fin 10)) :=
  {({0, 1, 2} : Finset (Fin 10)), {3, 4, 5}, {6, 7, 8}}

/-- The three Swordfish covers; the first contains target `9`. -/
def swordfishCovers : Finset (Finset (Fin 10)) :=
  {({0, 6, 9} : Finset (Fin 10)), {1, 3}, {4, 7}}

/-- The scopes of the Swordfish witness. -/
def swordfishScopes : Scopes (Fin 10) := swordfishBases ∪ swordfishCovers

/-- Three clues with value `2` leave two positions for `0` in each base. -/
def swordfishState : State (Fin 10) (Fin 3) := fun c =>
  if c = 2 ∨ c = 5 ∨ c = 8 then some 2 else none

/-- A solution of the Swordfish witness: `0, 1, 2, 0, 1, 2, 1, 0, 2, 2`. -/
def swordfishSolution : Solution (Fin 10) (Fin 3) := fun c =>
  if c = 0 ∨ c = 3 ∨ c = 7 then 0 else if c = 1 ∨ c = 4 ∨ c = 6 then 1 else 2

set_option maxHeartbeats 1000000 in
/-- The Swordfish solution satisfies the scopes and clues. -/
theorem swordfish_compatible :
    State.Compatible swordfishScopes swordfishState swordfishSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [swordfishScopes, Finset.mem_union, swordfishBases, swordfishCovers,
      Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [swordfishSolution]
  · intro c v hv
    fin_cases c <;> simp_all [swordfishState, swordfishSolution]

/-- In the Swordfish witness, every free cell is a candidate for `0`. -/
private theorem swordfish_candidate {c : Fin 10} (hfree : swordfishState c = none) :
    State.Candidate swordfishScopes swordfishState c 0 :=
  fish_candidate_of_no_clue hfree (by intro d; fin_cases d <;> decide)

/-- The Swordfish pattern with spots `{0, 1}`, `{3, 4}` and `{6, 7}`. -/
def swordfishFish : Fish swordfishScopes swordfishState swordfishBases swordfishCovers 0 where
  bases_mem := fun _ ha => Finset.mem_union.mpr (Or.inl ha)
  covers_mem := fun _ hu => Finset.mem_union.mpr (Or.inr hu)
  bases_disjoint := by
    intro a ha b hb hne
    simp only [swordfishBases, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  card_eq := by decide
  confined := by
    intro a ha c hc hcan
    have hfree := hcan.1
    clear hcan
    simp only [swordfishBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> fin_cases c <;>
      first
      | exact ⟨{0, 6, 9}, by decide, by decide⟩
      | exact ⟨{1, 3}, by decide, by decide⟩
      | exact ⟨{4, 7}, by decide, by decide⟩
      | simp_all [swordfishState]
  nonempty := by
    intro a ha
    simp only [swordfishBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by decide, swordfish_candidate rfl⟩
    · exact ⟨3, by decide, swordfish_candidate rfl⟩
    · exact ⟨6, by decide, swordfish_candidate rfl⟩

/-- The Swordfish justifies removing `0` from cell `9`, where `0` is still a candidate. -/
theorem witness_swordfish_fires :
    (candidateBoard swordfishScopes swordfishState).cands 9 0 ∧
      Justified swordfishScopes (candidateBoard swordfishScopes swordfishState) (Effect.elim 9 0) := by
  refine ⟨Or.inr (swordfish_candidate rfl), ?_⟩
  apply swordfish_elim_justified swordfishFish (by decide) 9
    (u := ({0, 6, 9} : Finset (Fin 10))) (by decide) (by decide)
  · rintro ⟨a, ha, h9, _⟩
    simp only [swordfishBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact absurd h9 (by decide)
  · intro σ hσ a ha
    refine hidden_present_of_full_house a (swordfishFish.bases_mem a ha) ?_ 0 σ hσ
    simp only [swordfishBases, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> decide

/-- Two disjoint full houses and an incomplete scope. -/
def fishCounterScopes : Scopes (Fin 4) := {({0, 1} : Finset (Fin 4)), {2, 3}, {1}}

/-- The empty state for the presence and cardinality counterexamples. -/
def fishCounterEmpty : State (Fin 4) (Fin 2) := fun _ => none

/-- The state for the nonemptiness counterexample: `0` is fixed in the first base. -/
def fishCounterClue : State (Fin 4) (Fin 2) := fun c => if c = 0 then some 0 else none

/-- One solution shared by the three counterexamples: `0, 1, 0, 1`. -/
def fishCounterSolution : Solution (Fin 4) (Fin 2) := fun c =>
  if c = 0 ∨ c = 2 then 0 else 1

/-- The solution refutes elimination in both counterexample states. -/
theorem fishCounter_compatible :
    State.Compatible fishCounterScopes fishCounterEmpty fishCounterSolution ∧
      State.Compatible fishCounterScopes fishCounterClue fishCounterSolution := by
  have hsol : IsSolution fishCounterScopes fishCounterSolution := by
    intro s hs
    simp only [fishCounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    all_goals
      intro c d hc hd heq
      fin_cases c <;> fin_cases d <;> simp_all [fishCounterSolution]
  refine ⟨⟨hsol, ?_⟩, ⟨hsol, ?_⟩⟩
  · intro c v hv
    simp [fishCounterEmpty] at hv
  · intro c v hv
    fin_cases c <;> simp_all [fishCounterClue, fishCounterSolution]

/-- In the empty state every cell is a candidate for `0`. -/
private theorem fishCounter_candidate (c : Fin 4) :
    State.Candidate fishCounterScopes fishCounterEmpty c 0 :=
  fish_candidate_of_no_clue rfl (fun _ => by simp [fishCounterEmpty])

/-- Without presence: base `{1}` is confined to `{0, 1}`, but a solution has `0`
    at target `0` outside the base. All the premises of `Fish` hold. -/
theorem counterexample_fish_without_presence :
    Nonempty (Fish fishCounterScopes fishCounterEmpty
      {({1} : Finset (Fin 4))} {({0, 1} : Finset (Fin 4))} 0) ∧
    (¬ ∃ c ∈ ({1} : Finset (Fin 4)), fishCounterSolution c = 0) ∧
    ¬ Fish.IsSpot fishCounterScopes fishCounterEmpty {({1} : Finset (Fin 4))} 0 0 ∧
    ¬ Justified fishCounterScopes (candidateBoard fishCounterScopes fishCounterEmpty)
      (Effect.elim 0 0) := by
  refine ⟨⟨?_⟩, ?_, ?_, fish_not_justified_of_solution fishCounter_compatible.1 (by decide)⟩
  · refine ⟨?_, ?_, ?_, by decide, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      decide
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      decide
    · intro a ha b hb hne
      exact (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
    · intro a ha c hc _
      rw [Finset.mem_singleton.mp ha] at hc
      have hc' := Finset.mem_singleton.mp hc
      subst c
      exact ⟨{0, 1}, by decide, by decide⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact ⟨1, by decide, fishCounter_candidate 1⟩
  · rintro ⟨c, hc, hv⟩
    fin_cases c <;> simp_all [fishCounterSolution]
  · rintro ⟨a, ha, hc, _⟩
    rw [Finset.mem_singleton.mp ha] at hc
    exact absurd hc (by decide)

/-- With one cover too many, full-house base `{0, 1}` cannot saturate both covers.
    Cover `{2, 3}` carries `0` at `2`, outside the base; presence, nonemptiness
    and confinement are not enough. -/
theorem counterexample_fish_without_equal_card :
    let a : Finset (Fin 4) := {0, 1}
    let u : Finset (Fin 4) := {2, 3}
    let bases : Finset (Finset (Fin 4)) := {a}
    let covers : Finset (Finset (Fin 4)) := {a, u}
    (∀ b ∈ bases, b ∈ fishCounterScopes) ∧ (∀ w ∈ covers, w ∈ fishCounterScopes) ∧
    (∀ b ∈ bases, ∀ d ∈ bases, b ≠ d → Disjoint b d) ∧
    bases.card ≠ covers.card ∧
    (∀ b ∈ bases, ∀ c ∈ b, State.Candidate fishCounterScopes fishCounterEmpty c 0 →
      ∃ w ∈ covers, c ∈ w) ∧
    (∀ b ∈ bases, ∃ c ∈ b, State.Candidate fishCounterScopes fishCounterEmpty c 0) ∧
    (∀ σ : Solution (Fin 4) (Fin 2), State.Compatible fishCounterScopes fishCounterEmpty σ →
      ∀ b ∈ bases, ∃ c ∈ b, σ c = 0) ∧
    u ∈ covers ∧ (2 : Fin 4) ∈ u ∧
    ¬ Fish.IsSpot fishCounterScopes fishCounterEmpty bases 0 2 ∧
    ¬ Justified fishCounterScopes (candidateBoard fishCounterScopes fishCounterEmpty)
      (Effect.elim 2 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, by decide, by decide, ?_,
    fish_not_justified_of_solution fishCounter_compatible.1 (by decide)⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb]
    decide
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> decide
  · intro b hb d hd hne
    exact (hne ((Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hd).symm)).elim
  · intro b hb c hc _
    rw [Finset.mem_singleton.mp hb] at hc
    exact ⟨{0, 1}, by decide, hc⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ⟨0, by decide, fishCounter_candidate 0⟩
  · intro σ hσ b hb
    rw [Finset.mem_singleton.mp hb]
    exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ
  · rintro ⟨b, hb, hc, _⟩
    rw [Finset.mem_singleton.mp hb] at hc
    exact absurd hc (by decide)

/-- In base `{0, 1}`, the clue `0` rules out every candidate position for `0`. -/
private theorem fishCounter_no_spot (c : Fin 4) (hc : c ∈ ({0, 1} : Finset (Fin 4))) :
    ¬ State.Candidate fishCounterScopes fishCounterClue c 0 := by
  have h : c = 0 ∨ c = 1 := by simpa using hc
  rcases h with rfl | rfl
  · intro hcan
    exact absurd hcan.1 (by decide)
  · intro hcan
    have hpeer : IsPeer fishCounterScopes 1 0 :=
      ⟨by decide, ⟨({0, 1} : Finset (Fin 4)), by decide, by decide, by decide⟩⟩
    exact hcan.2 0 hpeer (by decide)

/-- Without nonemptiness, confinement is vacuous even though presence is guaranteed.
    Cover `{2, 3}` can carry `0` at target `2`. -/
theorem counterexample_fish_without_nonempty :
    let a : Finset (Fin 4) := {0, 1}
    let u : Finset (Fin 4) := {2, 3}
    let bases : Finset (Finset (Fin 4)) := {a}
    let covers : Finset (Finset (Fin 4)) := {u}
    (∀ b ∈ bases, b ∈ fishCounterScopes) ∧ (∀ w ∈ covers, w ∈ fishCounterScopes) ∧
    (∀ b ∈ bases, ∀ d ∈ bases, b ≠ d → Disjoint b d) ∧
    bases.card = covers.card ∧
    (∀ b ∈ bases, ∀ c ∈ b, State.Candidate fishCounterScopes fishCounterClue c 0 →
      ∃ w ∈ covers, c ∈ w) ∧
    (¬ ∃ c ∈ a, State.Candidate fishCounterScopes fishCounterClue c 0) ∧
    (∀ σ : Solution (Fin 4) (Fin 2), State.Compatible fishCounterScopes fishCounterClue σ →
      ∀ b ∈ bases, ∃ c ∈ b, σ c = 0) ∧
    u ∈ covers ∧ (2 : Fin 4) ∈ u ∧
    ¬ Fish.IsSpot fishCounterScopes fishCounterClue bases 0 2 ∧
    ¬ Justified fishCounterScopes (candidateBoard fishCounterScopes fishCounterClue)
      (Effect.elim 2 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, by decide, by decide, ?_,
    fish_not_justified_of_solution fishCounter_compatible.2 (by decide)⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb]
    decide
  · intro w hw
    rw [Finset.mem_singleton.mp hw]
    decide
  · intro b hb d hd hne
    exact (hne ((Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hd).symm)).elim
  · intro b hb c hc hcan
    rw [Finset.mem_singleton.mp hb] at hc
    exact (fishCounter_no_spot c hc hcan).elim
  · rintro ⟨c, hc, hcan⟩
    exact fishCounter_no_spot c hc hcan
  · intro σ hσ b hb
    rw [Finset.mem_singleton.mp hb]
    exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ
  · rintro ⟨b, hb, hc, _⟩
    rw [Finset.mem_singleton.mp hb] at hc
    exact absurd hc (by decide)

end Sudoku_en
