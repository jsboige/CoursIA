import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles

/-!
# Sudoku.HiddenSets — les ensembles cachés

T5b de #29197 (volet 4 de l'EPIC #26242), sous-issue #30561.

`Sudoku.NakedSets` (T5a) a relié les ensembles nus au cadre de `Sudoku.Step`. Il manquait
la règle duale, celle que le solveur Python nomme `_hidden_tuple` (`inference_trace.py`,
lignes 488-524) : la paire, le triplet et le quadruplet **cachés**.

## La règle

`n` valeurs d'une portée dont les positions candidates (cases vides) sont confinées à `n`
cases exactement — ces `n` valeurs occupent ces `n` cases, donc tout **autre** candidat de
ces cases est éliminé.

L'ensemble caché lit la contrainte sur les **valeurs** là où l'ensemble nu la lit sur les
**cases** : `n` cases y portent exactement `n` valeurs, et l'argument s'inverse — ce ne
sont plus les cases qui épuisent leurs candidats, ce sont les valeurs qui épuisent leurs
positions.

## La prémisse de plus

La dualité n'est pas gratuite. L'ensemble nu se prouve sur une portée quelconque ;
l'ensemble caché exige que chaque valeur du jeu soit **présente** dans la portée dans
toute solution compatible. `HiddenCombo.values_eq_image` en fait le cœur de la preuve :
les cases du combo portent exactement les valeurs du jeu. `hidden_present_of_full_house`
fournit cette présence dès que la portée est pleine maison, et
`counterexample_hidden_combo_without_presence` montre que sans elle l'élimination n'est
pas justifiée.

## La preuve

- `hidden_present_of_full_house` : dans une portée pleine maison, toute solution
  compatible porte chaque valeur quelque part dans la portée ;
- `HiddenCombo.values_eq_image` : l'image des cases du combo est exactement le jeu de
  valeurs — chaque valeur est portée par une case libre, donc candidate, donc confinée,
  et deux cases du combo ne portent pas la même valeur ;
- `hidden_combo_elim_justified` : une valeur hors du jeu n'est donc pas celle d'une case
  du combo ; `justified_preserves` (T3) conclut.

## Ce que la tranche vérifie

- `witness_hidden_pair_fires` : une paire cachée justifie une élimination **réelle** — la
  case `0` avait quatre candidats, elle perd `2` ;
- `witness_hidden_pair_outside_not_justified` : la règle ne dit rien des cellules **hors**
  du combo — y éliminer une valeur hors du jeu n'est pas justifié ;
- `witness_hidden_pair_inside_not_justified` : la règle ne dit pas quelle case du combo
  porte quelle valeur — y éliminer une valeur **du** jeu n'est pas justifié ;
- `counterexample_hidden_combo_without_presence` : sans la maison pleine, un vrai
  `HiddenCombo` justifie une élimination fausse.
-/

namespace Sudoku

variable {ι V : Type*}

/-- **La prémisse de plus.** Dans une portée **pleine maison** — autant de cellules que de
    valeurs —, toute solution compatible porte chaque valeur quelque part dans la portée.

    C'est l'argument de pigeonhole que `Sudoku.Basic` fournit déjà (`full_house_present`) ;
    ce module le transporte au niveau de l'état compatible, qui est celui dont les règles
    d'inférence disposent. -/
theorem hidden_present_of_full_house [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] {scopes : Scopes ι} {st : State ι V} (s : Finset ι) (hs : s ∈ scopes)
    (hcard : s.card = Fintype.card V) :
    ∀ v : V, ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ s, σ c = v := by
  intro v σ hσ
  exact full_house_present σ s v hcard (hσ.1 s hs)

/-- Un **ensemble caché** d'ordre `n` dans la portée `s` : `n` valeurs dont toutes les
    positions candidates dans `s` sont confinées à `n` cases libres.

    C'est la traduction de `_hidden_tuple` (Python) : les valeurs `vals` n'ont de
    positions candidates (cases vides) qu'en les cases `cells`, qui sont en nombre égal.
    `confined` porte le confinement, `vals_cover` l'existence d'au moins une position par
    valeur — sans elle, une valeur déjà fixée ailleurs dans la portée compterait pour une
    valeur « cachée » qui ne l'est pas, et l'élimination deviendrait fausse. -/
structure HiddenCombo (scopes : Scopes ι) (st : State ι V) (s : Finset ι) (n : ℕ) where
  /-- Les cases du combo, en nombre `n`. -/
  cells : Finset ι
  /-- Les valeurs du combo, en nombre `n`. -/
  vals : Finset V
  /-- Les cases du combo sont dans la portée. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- Les cases du combo sont libres. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- **Le confinement** : dans la portée, une valeur du combo n'est candidate qu'en une
      case du combo. -/
  confined : ∀ v ∈ vals, ∀ c ∈ s, State.Candidate scopes st c v → c ∈ cells
  /-- Chaque valeur du combo a au moins une position candidate. -/
  vals_cover : ∀ v ∈ vals, ∃ c ∈ cells, State.Candidate scopes st c v
  /-- Autant de cases que l'ordre du combo. -/
  cells_card : cells.card = n
  /-- Autant de valeurs que l'ordre du combo. -/
  vals_card : vals.card = n

/-- **Le cœur de la preuve.** Les cases d'un ensemble caché portent exactement les valeurs
    du combo, dans toute solution compatible : l'image de `cells` par `σ` est `vals`.

    L'argument est un pigeonhole inversé. Chaque valeur du jeu est portée par une case de
    la portée (présence), et cette case est **libre** : si elle était fixée à cette
    valeur, `vals_cover` offrirait une position candidate en une case du combo, que cette
    paire fixée interdit. La valeur y est donc candidate, donc confinée au combo. Le jeu
    est ainsi inclus dans l'image, et l'image compte `n` valeurs distinctes parce que `σ`
    est injective sur une portée. -/
theorem HiddenCombo.values_eq_image [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) (hs : s ∈ scopes)
    (hpresent : ∀ v ∈ K.vals, ∃ c ∈ s, σ c = v) : K.cells.image σ = K.vals := by
  have hinj : Set.InjOn σ K.cells := by
    intro c hc c' hc' heq
    exact hσ.1 s hs (K.cells_mem c hc) (K.cells_mem c' hc') heq
  have hsub : K.vals ⊆ K.cells.image σ := by
    intro v hv
    obtain ⟨c, hcs, hcv⟩ := hpresent v hv
    have hfree : st c = none := by
      cases hst : st c with
      | none => rfl
      | some w =>
          exfalso
          obtain ⟨c', hc'K, hcand⟩ := K.vals_cover v hv
          have hw : w = v := (hσ.2 c w hst).symm.trans hcv
          have hstv : st c = some v := by rw [hst, hw]
          have hcc : c ≠ c' := by
            intro h
            rw [h] at hstv
            rw [K.cells_free c' hc'K] at hstv
            simp at hstv
          exact hcand.2 c ⟨hcc.symm, s, hs, K.cells_mem c' hc'K, hcs⟩ hstv
    have hcand : State.Candidate scopes st c v := by
      rw [← hcv]
      exact State.candidate_of_compatible hσ hfree
    exact Finset.mem_image.mpr ⟨c, K.confined v hv c hcs hcand, hcv⟩
  have hcard : (K.cells.image σ).card = K.vals.card := by
    rw [Finset.card_image_of_injOn hinj, K.cells_card, K.vals_card]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm

/-- **La règle.** Dans un ensemble caché, toute valeur **hors du jeu** peut être retirée
    des candidats de toute case **du combo** : aucune solution compatible ne la porte en
    cette case. -/
theorem hidden_combo_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) := by
  apply Justified.elim
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  have himage : K.cells.image σ = K.vals :=
    K.values_eq_image σ hstate hs (fun v hv => hpresent v hv σ hstate)
  intro hval
  have hmem : σ c ∈ K.cells.image σ := Finset.mem_image.mpr ⟨c, hc, rfl⟩
  rw [himage] at hmem
  exact hw (hval ▸ hmem)

/-- **Corollaire du volet 4.** Une élimination par ensemble caché préserve exactement les
    solutions compatibles du plateau. -/
theorem hidden_combo_preserves [DecidableEq ι] [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : HiddenCombo scopes st s n) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_combo_elim_justified K hs c w hc hw hpresent)

/-- **Instance, `n = 2` — la paire cachée.** -/
theorem hidden_pair_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 2) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **Instance, `n = 3` — le triplet caché.** -/
theorem hidden_triple_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 3) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **Instance, `n = 4` — le quadruplet caché.** -/
theorem hidden_quad_elim_justified [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} (K : HiddenCombo scopes st s 4) (hs : s ∈ scopes) (c : ι) (w : V)
    (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution ι V, State.Compatible scopes st σ →
      ∃ c ∈ s, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw hpresent

/-- **Sur le 9×9 concret.** Les 27 portées sont pleines maisons
    (`sudokuScopes_full_house`, T4) : la prémisse de présence y est dispensée par la
    géométrie, et la règle s'applique telle quelle. -/
theorem hidden_combo_elim_justified_nine (st : State (Fin 81) (Fin 9))
    {s : Finset (Fin 81)} {n : ℕ} (K : HiddenCombo Certificate.sudokuScopes st s n)
    (hs : s ∈ Certificate.sudokuScopes) (c : Fin 81) (w : Fin 9) (hc : c ∈ K.cells)
    (hw : w ∉ K.vals) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c w) :=
  hidden_combo_elim_justified K hs c w hc hw
    (fun v _ σ hσ => hidden_present_of_full_house s hs (sudokuScopes_full_house s hs) v σ hσ)

/-! ## Témoins -/

/-! ### Le témoin de non-vacuité

Huit cases, quatre valeurs. Une portée de quatre cases `{0, 1, 2, 3}` et quatre portées de
deux cases : `{2, 4}`, `{2, 5}`, `{3, 6}`, `{3, 7}`. Les cases `4` et `6` portent `0`,
les cases `5` et `7` portent `1`. Alors :

- les cases `0` et `1` ont les quatre valeurs pour candidats ;
- les cases `2` et `3` n'ont que `2` et `3` pour candidats.

Dans la portée pleine maison `{0, 1, 2, 3}`, les valeurs `0` et `1` n'ont de positions
candidates qu'en les cases `0` et `1` : la paire cachée `{0, 1}` tient dans les cases
`{0, 1}`, et la case `0` perd `2` et `3`.

La géométrie ne prétend pas isoler la règle. Les cases de la portée hors d'un ensemble
caché n'ont pour candidats que les valeurs hors du jeu (`confined`) : elles en sont le
miroir, un ensemble nu — ici les cases `2` et `3`, de candidats `{2, 3}`. Ce que le témoin
établit se lit sur ses énoncés : l'élimination de `2` en la case `0` est `Justified` à partir
du seul ensemble caché (`witness_hidden_pair_fires`), et le cas n'est pas dégénéré — la
case est libre et `2` y était candidate (`witness_hidden_pair_mords`). Une portée de trois
cases n'aurait pas fait un témoin : la case hors de la paire y serait un single nu. Et il a
fallu retirer `0` et `1` des candidats de chacune des cases `2` et `3`, d'où les quatre
portées de deux cases, une par valeur. -/

/-- Les portées du témoin : une de quatre cases, quatre de deux cases. -/
def hiddenWitnessScopes : Scopes (Fin 8) :=
  {({0, 1, 2, 3} : Finset (Fin 8)), ({2, 4} : Finset (Fin 8)), ({2, 5} : Finset (Fin 8)),
    ({3, 6} : Finset (Fin 8)), ({3, 7} : Finset (Fin 8))}

/-- L'état du témoin : `0` en les cases `4` et `6`, `1` en les cases `5` et `7`. -/
def hiddenWitnessState : State (Fin 8) (Fin 4) :=
  fun c => if c = 4 then some 0 else if c = 5 then some 1
    else if c = 6 then some 0 else if c = 7 then some 1 else none

/-- Une solution du témoin : les cases `0` à `3` portent `0`, `1` et les deux valeurs
    `2`, `3` — dans un ordre ou dans l'autre selon `b`. -/
def hiddenWitnessSolution (b : Bool) : Solution (Fin 8) (Fin 4) :=
  fun c => if c = 1 then 1 else if c = 2 then (if b then 3 else 2)
    else if c = 3 then (if b then 2 else 3)
    else if c = 5 then 1 else if c = 7 then 1 else 0

/-- Les cases `0` et `1` du témoin ont les quatre valeurs pour candidats : leurs paires
    sont toutes libres. -/
theorem hidden_witness_candidate_zero (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 0 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h0s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8)) ∨ s = ({2, 4} : Finset (Fin 8)) ∨
      s = ({2, 5} : Finset (Fin 8)) ∨ s = ({3, 6} : Finset (Fin 8)) ∨
      s = ({3, 7} : Finset (Fin 8)) := by
    simpa [hiddenWitnessScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [hiddenWitnessState]

theorem hidden_witness_candidate_one (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 1 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h1s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8)) ∨ s = ({2, 4} : Finset (Fin 8)) ∨
      s = ({2, 5} : Finset (Fin 8)) ∨ s = ({3, 6} : Finset (Fin 8)) ∨
      s = ({3, 7} : Finset (Fin 8)) := by
    simpa [hiddenWitnessScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [hiddenWitnessState]

/-- Les candidats de la case `2` du témoin sont `2` et `3` : ses paires `4` et `5` portent
    `0` et `1`. -/
theorem hidden_witness_candidate_two (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 2 v ↔ v = 2 ∨ v = 3 := by
  have hpeer4 : IsPeer hiddenWitnessScopes 2 4 :=
    ⟨by decide, ⟨({2, 4} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  have hpeer5 : IsPeer hiddenWitnessScopes 2 5 :=
    ⟨by decide, ⟨({2, 5} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 4 hpeer4
    have h1 := h.2 5 hpeer5
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]

/-- Les candidats de la case `3` du témoin sont `2` et `3` : ses paires `6` et `7` portent
    `0` et `1`. -/
theorem hidden_witness_candidate_three (v : Fin 4) :
    State.Candidate hiddenWitnessScopes hiddenWitnessState 3 v ↔ v = 2 ∨ v = 3 := by
  have hpeer6 : IsPeer hiddenWitnessScopes 3 6 :=
    ⟨by decide, ⟨({3, 6} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  have hpeer7 : IsPeer hiddenWitnessScopes 3 7 :=
    ⟨by decide, ⟨({3, 7} : Finset (Fin 8)), by simp [hiddenWitnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 6 hpeer6
    have h1 := h.2 7 hpeer7
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [hiddenWitnessState]

/-- Le témoin, ni `0` ni `1` n'étant candidates des cases `2` et `3`. -/
theorem hidden_witness_not_candidate {c : Fin 8} (hcs : c = 2 ∨ c = 3) {v : Fin 4}
    (hv : v = 0 ∨ v = 1) : ¬ State.Candidate hiddenWitnessScopes hiddenWitnessState c v := by
  rcases hcs with rfl | rfl
  · rcases hv with rfl | rfl <;> intro h
    · exact absurd ((hidden_witness_candidate_two 0).mp h) (by decide)
    · exact absurd ((hidden_witness_candidate_two 1).mp h) (by decide)
  · rcases hv with rfl | rfl <;> intro h
    · exact absurd ((hidden_witness_candidate_three 0).mp h) (by decide)
    · exact absurd ((hidden_witness_candidate_three 1).mp h) (by decide)

/-- Les solutions du témoin sont compatibles avec son état. -/
theorem hidden_witness_compatible (b : Bool) :
    State.Compatible hiddenWitnessScopes hiddenWitnessState (hiddenWitnessSolution b) := by
  cases b
  all_goals
    refine ⟨?_, ?_⟩
    · intro s hs
      have hmem : s = ({0, 1, 2, 3} : Finset (Fin 8))
          ∨ s = ({2, 4} : Finset (Fin 8)) ∨ s = ({2, 5} : Finset (Fin 8))
          ∨ s = ({3, 6} : Finset (Fin 8)) ∨ s = ({3, 7} : Finset (Fin 8)) := by
        simpa [hiddenWitnessScopes] using hs
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      all_goals
        intro c c' hc hc' heq
        fin_cases c <;> fin_cases c' <;> simp_all [hiddenWitnessSolution]
    · intro c v hv
      fin_cases c <;> simp_all [hiddenWitnessState, hiddenWitnessSolution]

/-- La paire cachée du témoin : dans la portée `{0, 1, 2, 3}`, les valeurs `{0, 1}` n'ont
    de positions candidates qu'en les cases `{0, 1}`. -/
def hiddenWitnessCombo :
    HiddenCombo hiddenWitnessScopes hiddenWitnessState ({0, 1, 2, 3} : Finset (Fin 8)) 2 where
  cells := ({0, 1} : Finset (Fin 8))
  vals := ({0, 1} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [hiddenWitnessState]
  confined := by
    intro v hv c hcs hcand
    have hcs' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by simpa using hcs
    have hv01 : v = 0 ∨ v = 1 := by simpa using hv
    rcases hcs' with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hcand (hidden_witness_not_candidate (Or.inl rfl) hv01)
    · exact absurd hcand (hidden_witness_not_candidate (Or.inr rfl) hv01)
  vals_cover := by
    intro v _
    exact ⟨0, by simp, hidden_witness_candidate_zero v⟩
  cells_card := by simp
  vals_card := by simp

/-- **La paire cachée justifie une élimination réelle.** Dans le témoin, la paire cachée
    `{0, 1}` de la portée `{0, 1, 2, 3}` interdit la valeur `2` en la case `0`.

    Le cas n'est pas dégénéré : la case `0` est **libre** et `2` y est encore candidate —
    voir `witness_hidden_pair_mords`. -/
theorem witness_hidden_pair_fires :
    Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 0 2) := by
  refine hidden_combo_elim_justified hiddenWitnessCombo (by simp [hiddenWitnessScopes]) 0 2
    (by simp [hiddenWitnessCombo]) (by simp [hiddenWitnessCombo])
    (fun v _ σ hσ =>
      hidden_present_of_full_house ({0, 1, 2, 3} : Finset (Fin 8))
        (by simp [hiddenWitnessScopes]) (by simp) v σ hσ)

/-- **L'élimination mord.** La valeur `2` est candidate de la case `0` avant l'élimination,
    et ne l'est plus après : la règle restreint le plateau des candidats. -/
theorem witness_hidden_pair_mords :
    (candidateBoard hiddenWitnessScopes hiddenWitnessState).cands 0 2
    ∧ ¬ (Effect.apply (candidateBoard hiddenWitnessScopes hiddenWitnessState)
        (Effect.elim 0 2)).cands 0 2 := by
  constructor
  · exact Or.inr (hidden_witness_candidate_zero 2)
  · simp [Effect.apply_elim]

/-! ### Les contre-exemples des variantes fausses -/

/-- **La règle ne dit rien des cases hors du combo.** La valeur `2` est hors du jeu
    `{0, 1}`, mais la retirer des candidats de la case `3` — qui n'est pas une case du
    combo — n'est pas justifié : la solution retournée est compatible et la porte
    précisément en cette case. -/
theorem witness_hidden_pair_outside_not_justified :
    ¬ Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 3 2) := by
  intro h
  have hcompat : Board.Compatible hiddenWitnessScopes
      (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (hiddenWitnessSolution true) :=
    (compatible_candidateBoard_iff hiddenWitnessScopes hiddenWitnessState _).mpr
      (hidden_witness_compatible true)
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **La règle ne dit pas quelle case du combo porte quelle valeur.** Retirer une valeur
    **du** jeu en une case du combo n'est pas justifié : la solution qui porte `0` en la
    case `0` est compatible, et la paire cachée ne dit pas laquelle de `0` et `1` y va. -/
theorem witness_hidden_pair_inside_not_justified :
    ¬ Justified hiddenWitnessScopes (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (Effect.elim 0 0) := by
  intro h
  have hcompat : Board.Compatible hiddenWitnessScopes
      (candidateBoard hiddenWitnessScopes hiddenWitnessState)
      (hiddenWitnessSolution false) :=
    (compatible_candidateBoard_iff hiddenWitnessScopes hiddenWitnessState _).mpr
      (hidden_witness_compatible false)
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-! ### Le contre-exemple d'une variante fausse

Sans la prémisse de présence, un vrai `HiddenCombo` justifie une élimination fausse.

Trois cases, quatre valeurs, une seule portée `{0, 1, 2}` — qui n'est pas pleine maison.
L'état fixe `2` en la case `2`. Dans la portée, les valeurs `0` et `1` n'ont de positions
candidates qu'en les cases `0` et `1` : le `HiddenCombo` tient, sans la présence de `1`,
que rien n'oblige dans une portée incomplète. La solution `3, 0, 2` — qui ne porte jamais
`1` — est compatible, et retirer `3` de la case `0` la perdrait. -/

def noHouseScopes : Scopes (Fin 3) := {({0, 1, 2} : Finset (Fin 3))}

/-- L'état du contre-exemple : `2` en la case `2`. -/
def noHouseState : State (Fin 3) (Fin 4) :=
  fun c => if c = 2 then some 2 else none

/-- Une solution compatible qui ne porte pas la valeur `1` : la portée n'étant pas pleine
    maison, rien ne l'y oblige. -/
def noHouseSolution : Solution (Fin 3) (Fin 4) :=
  fun c => if c = 0 then 3 else if c = 1 then 0 else 2

/-- Le combo du contre-exemple : `{0, 1}` en les cases `{0, 1}`, sans présence. -/
def noHouseCombo : HiddenCombo noHouseScopes noHouseState ({0, 1, 2} : Finset (Fin 3)) 2 where
  cells := ({0, 1} : Finset (Fin 3))
  vals := ({0, 1} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [noHouseState]
  confined := by
    intro v hv c hcs hcand
    have hcs' : c = 0 ∨ c = 1 ∨ c = 2 := by simpa using hcs
    rcases hcs' with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hcand.1 (by simp [noHouseState])
  vals_cover := by
    intro v hv
    have hv01 : v = 0 ∨ v = 1 := by simpa using hv
    refine ⟨0, by simp, ?_⟩
    rcases hv01 with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [noHouseState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [noHouseState]
  cells_card := by simp
  vals_card := by simp

/-- La solution du contre-exemple est compatible avec son état. -/
theorem noHouse_compatible : State.Compatible noHouseScopes noHouseState noHouseSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain rfl : s = ({0, 1, 2} : Finset (Fin 3)) := by
      simpa [noHouseScopes] using hs
    intro c c' hc hc' heq
    fin_cases c <;> fin_cases c' <;> simp_all [noHouseSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noHouseState, noHouseSolution]

/-- La valeur `1` du jeu n'est **pas** présente dans la portée de cette solution : la
    prémisse de `hidden_combo_elim_justified` est bien fausse ici. -/
theorem noHouse_present_fails :
    ¬ ∀ v ∈ noHouseCombo.vals, ∃ c ∈ ({0, 1, 2} : Finset (Fin 3)), noHouseSolution c = v := by
  intro h
  obtain ⟨c, _, hcv⟩ := h 1 (by simp [noHouseCombo])
  fin_cases c <;> simp_all [noHouseSolution]

/-- **Le contre-exemple.** Sans la maison pleine, un `HiddenCombo` véritable justifie une
    élimination fausse : retirer `3` de la case `0` perd la solution compatible `3, 0, 2`.
    La prémisse de présence n'est donc pas décorative. -/
theorem counterexample_hidden_combo_without_presence :
    ¬ Justified noHouseScopes (candidateBoard noHouseScopes noHouseState) (Effect.elim 0 3) := by
  intro h
  have hcompat : Board.Compatible noHouseScopes
      (candidateBoard noHouseScopes noHouseState) noHouseSolution :=
    (compatible_candidateBoard_iff noHouseScopes noHouseState noHouseSolution).mpr
      noHouse_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne rfl

end Sudoku
