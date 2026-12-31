import Mathlib
import Sudoku.Basic_en
import Sudoku.State_en
import Sudoku.Step_en
import Sudoku.Singles_en
import Sudoku.Certificate_en
import Sudoku.HiddenSets_en

namespace Sudoku_en

variable {ι V : Type*}

/-- The common premise of finned fish: pairwise disjoint bases, as many covers as
    bases, the positions of `v` in the bases, and the fins — the positions belonging
    to no cover. Unlike the ordinary fish, positions are not confined to the covers:
    fins remain possible, but all lie in a single block. Presence of the value in the
    bases is a separate premise. -/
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

/-- In a compatible solution, the cell carrying `v` in a base is a position of
    that base. If it were fixed, all candidate positions of the base would be ruled
    out. -/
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

/-- **The rule.** A cell of a cover, in the block of the fins, that is not a
    position cannot carry `v`. If a fin carries `v`, injectivity on the block rules
    it out of the target. Otherwise, each base places `v` in a position of a cover,
    the placements are distinct, and the pigeonhole principle fills every cover: the
    target's cover already carries `v` at a position, and injectivity on the cover
    rules out the target. -/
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

/-- An elimination by a finned fish preserves exactly the compatible solutions. -/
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

/-- Finned X-Wing: two bases and, by `FinnedFish.card_eq`, two covers. -/
theorem finned_x_wing_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) (_horder : F.base.card = 2) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not hpresent

/-- Finned Swordfish: three bases and three covers. -/
theorem finned_swordfish_elim_justified {scopes : Scopes ι} {st : State ι V} {v : V}
    (F : FinnedFish scopes st v) (_horder : F.base.card = 3) {c' : ι} {u : Finset ι}
    (hu : u ∈ F.cover) (hc'u : c' ∈ u) (hc'block : c' ∈ F.block)
    (hc'not : c' ∉ F.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∀ a ∈ F.base, ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not hpresent

/-- On the 9×9, each base is a full house among the 27 scopes:
    the geometry supplies presence. -/
theorem finned_elim_justified_nine (st : State (Fin 81) (Fin 9))
    {v : Fin 9} (F : FinnedFish Certificate.sudokuScopes st v)
    {c' : Fin 81} {u : Finset (Fin 81)} (hu : u ∈ F.cover) (hc'u : c' ∈ u)
    (hc'block : c' ∈ F.block) (hc'not : c' ∉ F.spots) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c' v) :=
  finned_elim_justified F hu hc'u hc'block hc'not (fun σ hσ a ha =>
    hidden_present_of_full_house a (F.base_mem a ha)
      (sudokuScopes_full_house a (F.base_mem a ha)) v σ hσ)

/-- A free cell is a candidate when no clue fixes the studied value. -/
private theorem finned_candidate_of_no_clue {scopes : Scopes ι} {st : State ι V}
    {v : V} {c : ι} (hfree : st c = none) (hclue : ∀ d, st d ≠ some v) :
    State.Candidate scopes st c v := by
  refine ⟨hfree, ?_⟩
  intro d _
  exact hclue d

/-- A compatible solution carrying the value at the target refutes the elimination. -/
private theorem finned_not_justified_of_solution {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} {c : ι} {v : V} (hσ : State.Compatible scopes st σ)
    (hval : σ c = v) :
    ¬ Justified scopes (candidateBoard scopes st) (Effect.elim c v) := by
  intro h
  have hcompat := (compatible_candidateBoard_iff scopes st σ).mpr hσ
  cases h with
  | elim hf => exact hf σ hcompat hval

/-- The two full bases of the finned X-Wing witness. -/
def finnedBases : Finset (Finset (Fin 9)) := {({0, 1, 2, 8} : Finset (Fin 9)), {3, 4, 5, 6}}

/-- The two covers of the witness; the first contains the target `7`. -/
def finnedCovers : Finset (Finset (Fin 9)) := {({0, 3, 7} : Finset (Fin 9)), {1, 4}}

/-- The witness scopes: bases, covers and the fin block `{6, 7, 8}`. -/
def finnedScopes : Scopes (Fin 9) :=
  finnedBases ∪ finnedCovers ∪ {({6, 7, 8} : Finset (Fin 9))}

/-- Two clues of value `3` leave six positions for `0`. -/
def finnedState : State (Fin 9) (Fin 4) := fun c =>
  if c = 2 ∨ c = 5 then some 3 else none

/-- A witness solution: `0, 1, 3, 2, 0, 3, 1, 3, 2`. -/
def finnedSolution : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 ∨ c = 4 then 0 else if c = 1 ∨ c = 6 then 1 else if c = 3 ∨ c = 8 then 2
    else 3

set_option maxHeartbeats 1000000 in
/-- The witness solution respects the scopes and the clues. -/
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

/-- In the witness, every free cell is a candidate for `0`. -/
private theorem finned_candidate {c : Fin 9} (hfree : finnedState c = none) :
    State.Candidate finnedScopes finnedState c 0 :=
  finned_candidate_of_no_clue hfree (by intro d; fin_cases d <;> decide)

set_option maxRecDepth 4096 in
/-- The finned X-Wing pattern: positions `{0, 1, 8}` and `{3, 4, 6}`,
    fins `{8, 6}` in the block `{6, 7, 8}`. -/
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

/-- The finned X-Wing justifies removing `0` from cell `7`, where `0` is
    still a candidate. -/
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

/-- The state shared by the cardinality and fin counterexamples:
    the clue `2` at cell `2`. -/
def finnedCounterState : State (Fin 4) (Fin 3) := fun c => if c = 2 then some 2 else none

/-- The fin counterexample's solution: `1, 0, 2, 0`. -/
def finnedCounterSolutionA : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 1 else if c = 1 ∨ c = 3 then 0 else 2

/-- The fin counterexample's scopes: base, cover and block `{3}`. -/
def finnedCounterScopesA : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), {0, 3}, {3}}

/-- The fin solution respects the scopes and the clue. -/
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

/-- Without `fins_mem`, the fin `1` carries `0` in a compatible solution and
    the target `3` is not eliminable: all other premises hold. -/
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

/-- The cardinality counterexample's solution: `0, 1, 2, 0`. -/
def finnedCounterSolutionB : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 ∨ c = 3 then 0 else if c = 1 then 1 else 2

/-- The cardinality counterexample's scopes: one base, two covers,
    the block `{3}`. -/
def finnedCounterScopesB : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), {0, 1}, {3}}

/-- The cardinality solution respects the scopes and the clue. -/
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

/-- With one cover too many, the base cannot saturate both
    covers: the cover `{3}` carries `0` at the target `3`, outside the
    positions. All premises hold except `card_eq`. -/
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

/-- A solution carrying `0` at the witness fin `8`: `1, 2, 3, 2, 0, 3, 1, 3, 0`. -/
def finnedCounterSolutionFin : Solution (Fin 9) (Fin 4) := fun c =>
  if c = 0 then 1 else if c = 1 ∨ c = 3 then 2 else if c = 4 ∨ c = 8 then 0
    else if c = 6 then 1 else 3

set_option maxHeartbeats 1000000 in
/-- The fin solution respects the witness scopes and clues. -/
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

/-- The target `8` is a fin: it is a position, and `fins_iff` puts it outside every
    cover. Such a target therefore always breaks two premises at once, and the
    elimination is not justified there. -/
theorem counterexample_finned_target_is_fin :
    ((8 : Fin 9) ∈ finnedFish.fins) ∧ ((8 : Fin 9) ∈ finnedFish.spots) ∧
      ¬ Justified finnedScopes (candidateBoard finnedScopes finnedState)
        (Effect.elim 8 0) :=
  ⟨show (8 : Fin 9) ∈ ({8, 6} : Finset (Fin 9)) by decide,
    show (8 : Fin 9) ∈ ({0, 1, 8, 3, 4, 6} : Finset (Fin 9)) by decide,
    finned_not_justified_of_solution finnedCounterFin_compatible (by decide)⟩

/-- A small finned fish on the scopes of the first counterexample: the base
    `{0, 1, 2}` also serves as the block, and the fin `1` lies in it. The fish is
    complete; only the chosen target can break a premise of the rule. -/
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

/-- The base of the small fish is a full house: the presence premise holds. -/
theorem finnedSmallFish_present :
    ∀ σ : Solution (Fin 4) (Fin 3),
      State.Compatible finnedCounterScopesA finnedCounterState σ →
      ∀ a ∈ finnedSmallFish.base, ∃ c ∈ a, σ c = 0 := by
  intro σ hσ a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact hidden_present_of_full_house _ (by decide) (by decide) 0 σ hσ

/-- The solution carrying `0` at position `0`: `0, 1, 2, 1`. -/
def finnedCounterSolutionSpot : Solution (Fin 4) (Fin 3) := fun c =>
  if c = 0 then 0 else if c = 2 then 2 else 1

/-- This solution respects the scopes and the clue. -/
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

/-- The target `0` is in the cover and in the block, but it is a position: a
    compatible solution carries `0` there. Only the premise that the target is not a
    position is broken. -/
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

/-- The target `3` is in the cover and is not a position, but it is outside the
    block: injectivity no longer ties it to the fin `1`, which carries `0`. Only the
    block premise is broken. -/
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

end Sudoku_en


