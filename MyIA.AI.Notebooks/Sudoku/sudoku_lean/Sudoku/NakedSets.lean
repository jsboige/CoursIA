import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles

/-!
# Sudoku.NakedSets — les ensembles nus

T5a de #29197 (volet 4 de l'EPIC #26242), sous-issue #30555.

`Sudoku.Singles` (T4) a instancié les deux règles à un candidat dans le cadre de
`Sudoku.Step` (T3) : un plateau, un effet, une prémisse `Justified`, et le lemme
`justified_preserves` — une étape justifiée préserve exactement l'ensemble des
solutions compatibles. Ce module traite la première des cinq fournées de T5, les
**ensembles nus** : `naked_pair`, `naked_triple` et `naked_quad` de
`inference_trace.py` (`_naked_pair`, lignes 337-367 ; `_naked_tuple(n, rule)`, lignes
440-486).

## La règle

`n` cellules **libres d'une même portée** (une ligne, une colonne, un bloc) dont
l'union des jeux de candidats compte exactement `n` valeurs : ces `n` cellules portent
alors exactement ces `n` valeurs, et aucune autre cellule de la portée ne peut en
porter une. Le code Python élimine ces valeurs des autres cellules libres de l'unité.

## La preuve

C'est un argument de tiroirs, et il tient en un lemme : `NakedCombo.values_eq_image`.
La solution est injective sur la portée — c'est une solution — donc son image sur les
`n` cellules du combo a `n` éléments ; chaque valeur de cette image est candidate en sa
cellule, donc appartient au jeu de valeurs ; un sous-ensemble de `n` éléments d'un
ensemble de `n` éléments est l'ensemble entier. L'énoncé de la règle,
`naked_combo_elim_justified`, en découle : une cellule de la portée hors du combo ne
peut porter aucune valeur du jeu, ce qui est exactement une élimination `Justified` au
sens de T3.

## Ce que la tranche vérifie

- les trois instances gelées dans `RULE_ORDER` (`naked_pair`, `naked_triple`,
  `naked_quad`) sont les cas `n = 2`, `3`, `4` ;
- le corollaire du volet 4 (`naked_combo_preserves`) : l'élimination préserve
  exactement les solutions compatibles du plateau ;
- `witness_naked_pair_fires` : le témoin de non-vacuité — la paire nue élimine une
  valeur qui est **encore candidate** dans une cellule libre de la portée ;
- `counterexample_naked_combo_unbalanced` : le contre-exemple d'une variante fausse,
  celle qui dispense le jeu de valeurs d'avoir autant d'éléments que le combo a de
  cellules ;
- `witness_naked_combo_not_justified` : le témoin négatif — sans contrainte, aucune
  élimination n'est justifiée.
-/

namespace Sudoku

variable {ι V : Type*}

/-- Un **ensemble nu** (un *combo nu*) : `n` cellules libres d'une même portée `s`,
    dont l'union des jeux de candidats est un jeu de `n` valeurs.

    C'est la prémisse de `_naked_tuple(n, rule)` (`inference_trace.py`), écrite en
    Lean : les cellules du combo sont dans la portée et libres, tout candidat d'une
    cellule du combo appartient au jeu de valeurs, toute valeur du jeu est candidate
    d'au moins une cellule du combo (le jeu est bien l'union), et les deux collections
    ont `n` éléments. -/
structure NakedCombo (scopes : Scopes ι) (st : State ι V) (s : Finset ι) (n : ℕ) where
  /-- Les cellules du combo. -/
  cells : Finset ι
  /-- Le jeu de valeurs que le combo occupe. -/
  vals : Finset V
  /-- Les cellules du combo appartiennent à la portée. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- Les cellules du combo sont libres. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- Tout candidat d'une cellule du combo appartient au jeu de valeurs. -/
  vals_sub : ∀ c ∈ cells, ∀ v, State.Candidate scopes st c v → v ∈ vals
  /-- Toute valeur du jeu est candidate d'au moins une cellule du combo : le jeu de
      valeurs est exactement l'union des jeux de candidats du combo. -/
  vals_cover : ∀ v ∈ vals, ∃ c ∈ cells, State.Candidate scopes st c v
  /-- Le combo compte `n` cellules. -/
  cells_card : cells.card = n
  /-- Le jeu de valeurs compte `n` éléments. -/
  vals_card : vals.card = n

/-- **Le principe des tiroirs.** Dans toute solution compatible, les `n` cellules de
    l'ensemble nu portent **exactement** les `n` valeurs de son jeu.

    La solution est injective sur la portée (une solution est toutes-distinctes sur
    chaque portée), donc son image sur les cellules du combo a autant d'éléments que
    le combo a de cellules ; chaque valeur de cette image est candidate en sa cellule,
    donc appartient au jeu de valeurs ; un sous-ensemble de `n` éléments d'un ensemble
    de `n` éléments est l'ensemble entier. -/
theorem NakedCombo.values_eq_image [DecidableEq V] {scopes : Scopes ι} {st : State ι V}
    {s : Finset ι} {n : ℕ} (K : NakedCombo scopes st s n) (σ : Solution ι V)
    (hσ : State.Compatible scopes st σ) (hs : s ∈ scopes) :
    K.cells.image σ = K.vals := by
  -- Injectivité de `σ` sur la portée.
  have hinj : Set.InjOn σ K.cells := by
    intro c hc c' hc' heq
    exact hσ.1 s hs (K.cells_mem c hc) (K.cells_mem c' hc') heq
  -- L'image est contenue dans le jeu de valeurs.
  have hsub : K.cells.image σ ⊆ K.vals := by
    intro v hv
    obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp hv
    have hcand : State.Candidate scopes st c (σ c) :=
      State.candidate_of_compatible hσ (K.cells_free c hc)
    have hmem : σ c ∈ K.vals := K.vals_sub c hc (σ c) hcand
    rw [← hcv]
    exact hmem
  -- L'image a autant d'éléments que le jeu de valeurs.
  have hcard : (K.cells.image σ).card = K.vals.card := by
    rw [Finset.card_image_of_injOn hinj, K.cells_card, K.vals_card]
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

/-- **L'énoncé de la règle de l'ensemble nu.** Aucune autre cellule de la portée ne
    peut porter une valeur du jeu : l'élimination de cette valeur est justifiée au sens
    de T3, sur le plateau des candidats de T4.

    C'est le pendant exact de ce que fait `_naked_tuple` en Python : la valeur `v` du
    jeu est retirée des candidats des autres cellules libres de l'unité. -/
theorem naked_combo_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι} {n : ℕ}
    (K : NakedCombo scopes st s n) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  apply Justified.elim
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  have himage : K.cells.image σ = K.vals := K.values_eq_image σ hstate hs
  have hmem : v ∈ K.cells.image σ := by rw [himage]; exact hv
  obtain ⟨c, hc, hcv⟩ := Finset.mem_image.mp hmem
  intro hval
  -- `c` et `c'` sont deux cellules distinctes de la portée : la solution y est
  -- injective, donc elles ne portent pas la même valeur.
  have hcc : c ≠ c' := by
    intro h
    exact hc'not (h ▸ hc)
  have hneq : σ c ≠ σ c' := by
    intro heq
    exact hcc (hstate.1 s hs (K.cells_mem c hc) hc's heq)
  exact hneq (hcv.trans hval.symm)

/-- **Corollaire du volet 4.** Un ensemble nu justifié préserve exactement les
    solutions compatibles du plateau. -/
theorem naked_combo_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι} {n : ℕ}
    (K : NakedCombo scopes st s n) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (naked_combo_elim_justified K hs c' v hc's hc'not hv)

/-- **La règle `naked_pair`, avec la prémisse du code.** Deux cellules libres d'une
    portée, de **même** jeu de candidats.

    C'est `_naked_pair` de `inference_trace.py` : les deux cellules ont exactement
    deux candidats, et ces deux jeux sont égaux. -/
structure NakedPair (scopes : Scopes ι) (st : State ι V) (s : Finset ι) where
  /-- Les deux cellules de la paire. -/
  cells : Finset ι
  /-- Le jeu de candidats partagé par les deux cellules. -/
  vals : Finset V
  /-- Les cellules appartiennent à la portée. -/
  cells_mem : ∀ c ∈ cells, c ∈ s
  /-- Les cellules sont libres. -/
  cells_free : ∀ c ∈ cells, st c = none
  /-- Les cellules ont le même jeu de candidats. -/
  same_cands : ∀ c ∈ cells, ∀ v, State.Candidate scopes st c v ↔ v ∈ vals
  /-- La paire compte deux cellules. -/
  cells_card : cells.card = 2
  /-- Le jeu de candidats compte deux valeurs. -/
  vals_card : vals.card = 2

/-- Une paire nue est un ensemble nu d'ordre deux : le cas général s'applique. -/
def NakedPair.toCombo {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedPair scopes st s) : NakedCombo scopes st s 2 where
  cells := K.cells
  vals := K.vals
  cells_mem := K.cells_mem
  cells_free := K.cells_free
  vals_sub := fun c hc v hv => (K.same_cands c hc v).mp hv
  vals_cover := by
    intro v hv
    have hne : K.cells.Nonempty := by
      have hne' : K.cells ≠ ∅ := by
        intro h
        have hz := Finset.card_eq_zero.mpr h
        rw [K.cells_card] at hz
        exact absurd hz (by decide)
      exact Finset.nonempty_iff_ne_empty.mpr hne'
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, hc, (K.same_cands c hc v).mpr hv⟩
  cells_card := K.cells_card
  vals_card := K.vals_card

/-- **La règle `naked_pair`.** Deux cellules libres d'une portée, de même jeu de
    candidats : les valeurs de ce jeu sont éliminées des autres cellules de la
    portée.

    Le code exige en outre que ce jeu ait exactement deux éléments ; l'énoncé est
    écrit comme le code, et la preuve passe par le cas général. -/
theorem naked_pair_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedPair scopes st s) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K.toCombo hs c' v hc's hc'not hv

/-- **La règle `naked_triple`.** Trois cellules libres d'une portée dont l'union des
    jeux de candidats compte exactement trois valeurs : ces valeurs sont éliminées des
    autres cellules de la portée.

    C'est `_naked_tuple(3, "naked_triple")` de `inference_trace.py`. -/
theorem naked_triple_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedCombo scopes st s 3) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K hs c' v hc's hc'not hv

/-- **La règle `naked_quad`.** Quatre cellules libres d'une portée dont l'union des
    jeux de candidats compte exactement quatre valeurs : ces valeurs sont éliminées
    des autres cellules de la portée.

    C'est `_naked_tuple(4, "naked_quad")` de `inference_trace.py`. -/
theorem naked_quad_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} {s : Finset ι}
    (K : NakedCombo scopes st s 4) (hs : s ∈ scopes) (c' : ι) (v : V)
    (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  naked_combo_elim_justified K hs c' v hc's hc'not hv

/-! ## Témoins -/

/-- **Le témoin négatif.** Sur l'état vide d'une grille sans contrainte, aucune
    élimination n'est justifiée : sans portée, la cellule visée peut porter la valeur
    éliminée. -/
theorem witness_naked_combo_not_justified :
    ¬ Justified (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (Effect.elim 0 0) := by
  intro h
  have hcompat : Board.Compatible (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (fun _ => (0 : Fin 2)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      exact absurd hs (by simp)
    · intro c v hv
      change State.empty c = some v at hv
      exact absurd hv (by simp [State.empty])
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [State.empty]
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne rfl

/-! ### Le témoin de non-vacuité

Une portée de quatre cellules et deux portées de deux cellules, sur six cellules et
quatre valeurs : la cellule `0` porte `0`, les cellules `4` et `5` portent `3`. Les
cellules `1` et `2` n'ont alors que `{1, 2}` pour candidats — la paire nue `{1, 2}`
dans la portée `{0, 1, 2, 3}` — et la cellule `3`, encore libre, garde `{1, 2, 3}` pour
candidats. La règle lui retire `1` : elle mord. -/

/-- Les portées du témoin : une portée de quatre cellules, et deux portées de deux
    cellules. -/
def witnessScopes : Scopes (Fin 6) :=
  {({0, 1, 2, 3} : Finset (Fin 6)), ({1, 4} : Finset (Fin 6)), ({2, 5} : Finset (Fin 6))}

/-- L'état du témoin : la cellule `0` porte `0`, les cellules `4` et `5` portent `3`. -/
def witnessState : State (Fin 6) (Fin 4) :=
  fun c => if c = 0 then some 0 else if c = 4 then some 3 else if c = 5 then some 3 else none

/-- Les candidats de la cellule `1` du témoin sont `1` et `2` : la cellule `0` est
    fixée à `0`, la cellule `4` à `3`, et toutes deux sont ses paires. -/
theorem witness_candidate_one (v : Fin 4) :
    State.Candidate witnessScopes witnessState 1 v ↔ v = 1 ∨ v = 2 := by
  have hpeer0 : IsPeer witnessScopes 1 0 :=
    ⟨by decide, ⟨({0, 1, 2, 3} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  have hpeer4 : IsPeer witnessScopes 1 4 :=
    ⟨by decide, ⟨({1, 4} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 0 hpeer0
    have h3 := h.2 4 hpeer4
    fin_cases v
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl h3
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]

/-- Les candidats de la cellule `2` du témoin sont `1` et `2` : la cellule `0` est
    fixée à `0`, la cellule `5` à `3`, et toutes deux sont ses paires. -/
theorem witness_candidate_two (v : Fin 4) :
    State.Candidate witnessScopes witnessState 2 v ↔ v = 1 ∨ v = 2 := by
  have hpeer0 : IsPeer witnessScopes 2 0 :=
    ⟨by decide, ⟨({0, 1, 2, 3} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  have hpeer5 : IsPeer witnessScopes 2 5 :=
    ⟨by decide, ⟨({2, 5} : Finset (Fin 6)), by simp [witnessScopes], by simp, by simp⟩⟩
  constructor
  · intro h
    have h0 := h.2 0 hpeer0
    have h3 := h.2 5 hpeer5
    fin_cases v
    · exact absurd rfl h0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl h3
  · intro hv
    rcases hv with rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]
    · refine ⟨rfl, ?_⟩
      intro c' _
      fin_cases c' <;> simp_all [witnessState]

/-- La paire nue du témoin : `{1, 2}` dans la portée `{0, 1, 2, 3}`, les deux cellules
    de même jeu de candidats `{1, 2}`. -/
def witnessPair : NakedPair witnessScopes witnessState ({0, 1, 2, 3} : Finset (Fin 6)) where
  cells := ({1, 2} : Finset (Fin 6))
  vals := ({1, 2} : Finset (Fin 4))
  cells_mem := by
    intro c hc
    fin_cases c <;> simp_all
  cells_free := by
    intro c hc
    fin_cases c <;> simp_all [witnessState]
  same_cands := by
    intro c hc v
    have hmem : c = 1 ∨ c = 2 := by simpa using hc
    rcases hmem with rfl | rfl
    · exact (witness_candidate_one v).trans (by simp)
    · exact (witness_candidate_two v).trans (by simp)
  cells_card := by simp
  vals_card := by simp

/-- **Le témoin de non-vacuité.** Dans le témoin, la paire nue `{1, 2}` de la portée
    `{0, 1, 2, 3}` interdit la valeur `1` en la cellule `3` : l'élimination est
    justifiée.

    Le cas n'est pas dégénéré : la cellule `3` est **libre** et `1` y est encore
    candidate — voir `witness_naked_pair_mords`. -/
theorem witness_naked_pair_fires :
    Justified witnessScopes (candidateBoard witnessScopes witnessState) (Effect.elim 3 1) := by
  refine naked_pair_elim_justified witnessPair (by simp [witnessScopes]) 3 1
    (by simp) (by simp [witnessPair]) (by simp [witnessPair])

/-- **L'élimination mord.** La valeur `1` est candidate de la cellule `3` avant
    l'élimination, et ne l'est plus après : la règle restreint le plateau des
    candidats. -/
theorem witness_naked_pair_mords :
    (candidateBoard witnessScopes witnessState).cands 3 1
    ∧ ¬ (Effect.apply (candidateBoard witnessScopes witnessState) (Effect.elim 3 1)).cands 3 1 := by
  constructor
  · refine Or.inr ?_
    refine ⟨rfl, ?_⟩
    intro c' _
    fin_cases c' <;> simp_all [witnessState]
  · simp [Effect.apply_elim]

/-! ### Le contre-exemple d'une variante fausse

La variante fausse dispense le jeu de valeurs d'avoir autant d'éléments que le combo
a de cellules. -/

/-- Les portées du contre-exemple : une portée unique de trois cellules. -/
def unbalancedScopes : Scopes (Fin 3) := {({0, 1, 2} : Finset (Fin 3))}

/-- L'état du contre-exemple : la grille est vide. -/
def unbalancedState : State (Fin 3) (Fin 3) := State.empty

/-- La solution du contre-exemple : la permutation identité. -/
def unbalancedSolution : Solution (Fin 3) (Fin 3) := fun c => c

/-- **Les prémisses de la variante fausse sont satisfaites.** Deux cellules libres,
    dont les candidats sont tous dans un jeu de **trois** valeurs, et chaque valeur du
    jeu candidate de l'une des cellules : toutes les prémisses de la règle sont
    réunies, sauf l'égalité des cardinaux — deux cellules pour trois valeurs. -/
theorem unbalanced_premises :
    (∀ c ∈ ({0, 1} : Finset (Fin 3)), unbalancedState c = none)
    ∧ (∀ c ∈ ({0, 1} : Finset (Fin 3)), ∀ v,
          State.Candidate unbalancedScopes unbalancedState c v
            → v ∈ ({0, 1, 2} : Finset (Fin 3)))
    ∧ (∀ v ∈ ({0, 1, 2} : Finset (Fin 3)), ∃ c ∈ ({0, 1} : Finset (Fin 3)),
          State.Candidate unbalancedScopes unbalancedState c v)
    ∧ ({0, 1} : Finset (Fin 3)).card ≠ ({0, 1, 2} : Finset (Fin 3)).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c _
    rfl
  · intro c _ v _
    fin_cases v <;> simp
  · intro v hv
    have hmem : v = 0 ∨ v = 1 ∨ v = 2 := by simpa using hv
    rcases hmem with rfl | rfl | rfl
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
    · refine ⟨0, ?_, ?_⟩
      · simp
      · refine ⟨rfl, ?_⟩
        intro c' _
        simp [unbalancedState, State.empty]
  · simp

/-- **Le contre-exemple d'une variante fausse.** La variante « des cellules, et un jeu
    de valeurs, sans compter » est fausse : sous ses prémisses — satisfaites par
    `unbalanced_premises` — l'élimination de la valeur `2` en la cellule `2` n'est pas
    justifiée.

    En effet, deux cellules pour trois valeurs : le principe des tiroirs ne s'applique
    plus, la troisième valeur peut rester dans l'unité, et la solution identité la
    place précisément en `2`. -/
theorem counterexample_naked_combo_unbalanced :
    ¬ Justified unbalancedScopes (candidateBoard unbalancedScopes unbalancedState)
      (Effect.elim 2 2) := by
  intro h
  have hcompat : Board.Compatible unbalancedScopes
      (candidateBoard unbalancedScopes unbalancedState) unbalancedSolution := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = ({0, 1, 2} : Finset (Fin 3)) := by
        simpa [unbalancedScopes] using hs
      intro c c' _ _ heq
      exact heq
    · intro c v hv
      change unbalancedState c = some v at hv
      have hn : unbalancedState c = none := rfl
      rw [hn] at hv
      exact absurd hv (by simp)
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [unbalancedState, State.empty]
  cases h with
  | elim hf =>
      have hne := hf unbalancedSolution hcompat
      exact absurd hne (by simp [unbalancedSolution])

end Sudoku
