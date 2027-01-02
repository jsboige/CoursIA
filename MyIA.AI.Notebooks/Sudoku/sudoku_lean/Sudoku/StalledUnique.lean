import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Certificate
import Sudoku.TraceCheck
import Sudoku.NakedSets

/-!
# Sudoku.StalledUnique — un état d'arrêt 9×9 non dégénéré, à solution unique

T7 de #29197 (volet 4 de l'EPIC #26242), étape 2 — l'instance non dégénérée que
`Sudoku.Stalled` laisse ouverte.

`Sudoku.Stalled` prouvait qu'un état à deux solutions arrête toutes les règles ;
son témoin est un `Fin 2` et la question d'un arrêt sur un état à solution
**unique** restait ouverte. `rule_class_coverage.py` (mesure sur 186 grilles du
pilote, 15 familles de règles) trouve 82 états d'arrêt, tous à solution unique ;
le plus simple, formalisé ici, compte 23 cases vides et 48 candidats. Le témoin
est donc une grille 9×9 réelle, non un jouet.

## Le témoin

- `stalledUniqueGrid` / `stalledUniqueState` : l'état d'arrêt, lu par index
  linéaire `r * 9 + c` ; `some` d'un chiffre `Fin 9` (chiffre 1–9 moins 1), ou
  `none` pour les 23 cases libres.
- `stalledUniqueSolutionGrid` / `stalledUniqueSolution` : la solution unique
  de cet état.
- Provenance : la grille d'origine (`807090004430870009000000830000000000060002001920308000000006090200700103308010400`) vient de
  `Sudoku_gen_moyen.txt` ; l'état d'arrêt (`807693004432870009609020837583107902764952381921308005105036098206780153308010406`) et sa solution
  (`857693214432871569619425837583167942764952381921348675145236798296784153378519426`) sont extraits par `rule_class_coverage.py` et certifiés par
  `scripts/stalled_unique_witness.py` (comptage de solutions borné à 2, donc
  l'unicité est constatée par l'organe Python, pas prouvée ici — voir
  « Frontière »).

## Ce qui est prouvé

- `stalledUnique_empty_cells`, `stalledUnique_candidate_total` : 23 cases
  libres, 48 candidats au total.
- `stalledUnique_solution_is_solution`, `stalledUnique_solution_agrees` :
  la solution témoin est une solution des 27 portées et concorde avec l'état.
  `stalledUnique_solution_compatible` et `stalledUnique_board_compatible` en
  tirent la compatibilité.
- `stalledUnique_free_cells_two_candidates` : chaque case libre a au moins
  deux candidats.
- `stalledUnique_no_naked_single`, `stalledUnique_no_hidden_single` : les
  prémisses des deux singles du lake (`Sudoku.Singles`) ne sont satisfaites
  nulle part sur cet état — les règles ne peuvent pas y s'appliquer.
  `stalledUnique_singles_stop` réunit ces résultats : l'état garde une
  solution compatible, et les deux singles ne peuvent pas le réduire.
- `stalledUnique_no_elim` : aucune élimination de la valeur portée par la
  solution témoin n'est justifiée.
- `stalledUnique_no_productive_naked_combo` : tout `NakedCombo` (ensemble nu
  de `Sudoku.NakedSets`) satisfait sur cet état est non-productif — aucune
  valeur du jeu n'est candidate d'une case libre de la portée hors du
  sous-ensemble. Les ensembles nus peuvent donc exister sur cet état, mais ils
  n'y suppriment aucun candidat.

Les faits calculatoires passent par `candB` (`Sudoku.TraceCheck`), prouvée
équivalente à `State.Candidate` (`candB_iff`) ; les énoncés exportés sont
écrits avec `State.Candidate`, comme les prémisses des règles.

## Frontière — assumée, pas maquillée

1. **L'unicité n'est pas prouvée en Lean.** La solution témoin est vérifiée
   compatible ; que toute solution compatible soit égale à elle demande un
   comptage de solutions sur 23 cases libres, qui relève d'un moteur de
   recherche formel (suite nommée). L'organe Python
   `scripts/stalled_unique_witness.py` le certifie par comptage borné à 2.
2. **Les autres familles** (ensembles cachés, candidats verrouillés,
   poissons et ailes) ne sont pas analysées ici. Pour les ensembles nus,
   `stalledUnique_no_productive_naked_combo` montre qu'ils ne suppriment aucun
   candidat, sans affirmer que leurs prémisses sont toujours fausses.
3. **La transcription** des chaînes de grille en littéraux Lean est constatée
   par l'organe Python, pas prouvée — même frontière que `Sudoku.TraceCheck`.

Le jumeau `StalledUnique_en.lean` porte le même code, documenté en anglais.
-/

namespace Sudoku
/-- La grille de l'état d'arrêt : 81 cases, `some` d'un chiffre `Fin 9` (chiffre
    1–9 moins 1) ou `none` pour les cases libres. -/
def stalledUniqueGrid : List (Option (Fin 9)) :=
  [
  some 7, none, some 6, some 5, some 8, some 2, none, none, some 3,
  some 3, some 2, some 1, some 7, some 6, none, none, none, some 8,
  some 5, none, some 8, none, some 1, none, some 7, some 2, some 6,
  some 4, some 7, some 2, some 0, none, some 6, some 8, none, some 1,
  some 6, some 5, some 3, some 8, some 4, some 1, some 2, some 7, some 0,
  some 8, some 1, some 0, some 2, none, some 7, none, none, some 4,
  some 0, none, some 4, none, some 2, some 5, none, some 8, some 7,
  some 1, none, some 5, some 6, some 7, none, some 0, some 4, some 2,
  some 2, none, some 7, none, some 0, none, some 3, none, some 5,
  ]

/-- L'état d'arrêt témoin : la grille lue par index linéaire `r * 9 + c`. -/
def stalledUniqueState : State (Fin 81) (Fin 9) :=
  fun i => stalledUniqueGrid.getD i.val none

/-- La grille de la solution unique de l'état d'arrêt : 81 chiffres `Fin 9`. -/
def stalledUniqueSolutionGrid : List (Fin 9) :=
  [
  7, 4, 6, 5, 8, 2, 1, 0, 3,
  3, 2, 1, 7, 6, 0, 4, 5, 8,
  5, 0, 8, 3, 1, 4, 7, 2, 6,
  4, 7, 2, 0, 5, 6, 8, 3, 1,
  6, 5, 3, 8, 4, 1, 2, 7, 0,
  8, 1, 0, 2, 3, 7, 5, 6, 4,
  0, 3, 4, 1, 2, 5, 6, 8, 7,
  1, 8, 5, 6, 7, 3, 0, 4, 2,
  2, 6, 7, 4, 0, 8, 3, 1, 5,
  ]

/-- La solution unique de l'état d'arrêt, lue par index linéaire. -/
def stalledUniqueSolution : Solution (Fin 81) (Fin 9) :=
  fun i => stalledUniqueSolutionGrid.getD i.val 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- L'état d'arrêt compte 23 cases libres. -/
theorem stalledUnique_empty_cells :
    (Finset.univ.filter (fun c : Fin 81 => stalledUniqueState c = none)).card = 23 := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- Le plateau candidat de l'état d'arrêt compte 48 candidats au total. -/
theorem stalledUnique_candidate_total :
    (∑ c : Fin 81,
      (Finset.univ.filter (fun v : Fin 9 => candB stalledUniqueState c v)).card) = 48 := by
  decide

/-- Vérification booléenne : l'image de la solution sur la portée `u` conserve
    le cardinal de la portée. -/
def stalledUniqueScopeDistinctB (u : Scope9) : Bool :=
  ((u.cells.image stalledUniqueSolution).card == u.cells.card)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
/-- Les 27 portées ont une image de cardinal égal. -/
theorem stalledUnique_scope_distinct : ∀ u : Scope9, stalledUniqueScopeDistinctB u = true := by
  decide +revert

theorem stalledUnique_allDistinctOn_cells (u : Scope9) :
    AllDistinctOn stalledUniqueSolution u.cells := by
  have h := stalledUnique_scope_distinct u
  unfold stalledUniqueScopeDistinctB at h
  rw [beq_iff_eq] at h
  intro c c' hc hc' heq
  exact (Finset.card_image_iff.mp h) hc hc' heq

/-- La solution témoin est une solution des 27 portées concrètes du 9×9. -/
theorem stalledUnique_solution_is_solution :
    IsSolution Certificate.sudokuScopes stalledUniqueSolution := by
  intro s hs
  rw [Scope9.mem_sudokuScopes_iff] at hs
  rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
  · exact stalledUnique_allDistinctOn_cells (.row r)
  · exact stalledUnique_allDistinctOn_cells (.col k)
  · exact stalledUnique_allDistinctOn_cells (.blk b)

instance : Decidable (AgreesWith stalledUniqueSolution stalledUniqueState) := by
  unfold AgreesWith
  exact inferInstance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- La solution témoin concorde avec l'état d'arrêt. -/
theorem stalledUnique_solution_agrees :
    AgreesWith stalledUniqueSolution stalledUniqueState := by
  decide

/-- La solution témoin est compatible avec l'état d'arrêt. -/
theorem stalledUnique_solution_compatible :
    State.Compatible Certificate.sudokuScopes stalledUniqueState stalledUniqueSolution :=
  ⟨stalledUnique_solution_is_solution, stalledUnique_solution_agrees⟩

/-- La solution témoin est compatible avec le plateau de candidats de l'état
    d'arrêt. -/
theorem stalledUnique_board_compatible :
    Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) stalledUniqueSolution :=
  (compatible_candidateBoard_iff _ _ _).mpr stalledUnique_solution_compatible

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- Chaque case libre a au moins deux candidats. -/
theorem stalledUnique_free_cells_two_candidates :
    ∀ c : Fin 81, stalledUniqueState c = none →
      ∃ v w : Fin 9, v ≠ w ∧ candB stalledUniqueState c v = true ∧
        candB stalledUniqueState c w = true := by
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- **Noyau calculatoire.** Aucune case libre n'a un candidat unique : la
    prémisse du single nu (`∀ w, Candidate c w ↔ w = v`) est fausse partout. -/
theorem stalledUnique_no_naked_single_cand :
    ∀ c : Fin 81, ∀ v : Fin 9, stalledUniqueState c = none →
      ¬ (∀ w : Fin 9, candB stalledUniqueState c w = true ↔ w = v) := by
  decide

/-- **Le single nu ne peut pas s'appliquer** : la prémisse de
    `naked_single_justified` est insatisfiable sur l'état d'arrêt. -/
theorem stalledUnique_no_naked_single (c : Fin 81) (v : Fin 9)
    (hfree : stalledUniqueState c = none)
    (hsing : ∀ w : Fin 9,
      State.Candidate Certificate.sudokuScopes stalledUniqueState c w ↔ w = v) : False := by
  refine stalledUnique_no_naked_single_cand c v hfree ?_
  intro w
  rw [candB_iff]
  exact hsing w

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
/-- **Noyau calculatoire.** Dans chaque portée, chaque valeur candidate d'une
    case libre a une seconde place candidate dans la même portée : la prémisse
    d'unicité du single caché est fausse partout. -/
theorem stalledUnique_no_hidden_single_cand :
    ∀ u : Scope9, ∀ c ∈ u.cells, ∀ v : Fin 9,
      stalledUniqueState c = none → candB stalledUniqueState c v = true →
      ∃ c' ∈ u.cells, c' ≠ c ∧ candB stalledUniqueState c' v = true := by
  decide +revert

/-- **Le single caché ne peut pas s'appliquer** : les prémisses de
    `hidden_single_justified` sont insatisfiables sur l'état d'arrêt. -/
theorem stalledUnique_no_hidden_single (s : Finset (Fin 81)) (c : Fin 81) (v : Fin 9)
    (hs : s ∈ Certificate.sudokuScopes) (hfree : stalledUniqueState c = none)
    (hcand : State.Candidate Certificate.sudokuScopes stalledUniqueState c v)
    (hcard : s.card = Fintype.card (Fin 9)) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c →
      ¬ State.Candidate Certificate.sudokuScopes stalledUniqueState c' v) : False := by
  rw [Scope9.mem_sudokuScopes_iff] at hs
  rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.row r) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.col k) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')
  · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
      stalledUnique_no_hidden_single_cand (.blk b) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
    exact huniq c' hc's hc'ne ((candB_iff _ _ _).mp hcand')

/-- Aucune élimination de la valeur portée par la solution témoin n'est
    justifiée : la solution témoin la porte. -/
theorem stalledUnique_no_elim (c : Fin 81) (v : Fin 9)
    (h : stalledUniqueSolution c = v) :
    ¬ Justified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) (Effect.elim c v) := by
  intro hjust
  cases hjust with
  | elim hf => exact hf stalledUniqueSolution stalledUnique_board_compatible h

/-- **La conclusion de T7 étape 2.** L'état d'arrêt garde une solution
    compatible, et les deux singles du lake ne peuvent pas le réduire : ni la
    prémisse du single nu ni celle du single caché ne sont satisfaites
    nulle part. -/
theorem stalledUnique_singles_stop :
    (∃ σ, Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes stalledUniqueState) σ) ∧
    (∀ c v, stalledUniqueState c = none →
      ¬ (∀ w : Fin 9,
        State.Candidate Certificate.sudokuScopes stalledUniqueState c w ↔ w = v)) ∧
    (∀ s ∈ Certificate.sudokuScopes, ∀ c ∈ s, ∀ v : Fin 9,
      stalledUniqueState c = none →
      State.Candidate Certificate.sudokuScopes stalledUniqueState c v →
      ∃ c' ∈ s, c' ≠ c ∧
        State.Candidate Certificate.sudokuScopes stalledUniqueState c' v) := by
  refine ⟨⟨stalledUniqueSolution, stalledUnique_board_compatible⟩, ?_, ?_⟩
  · intro c v hfree hsing
    exact stalledUnique_no_naked_single c v hfree hsing
  · intro s hs c hcmem v hfree hcand
    rw [Scope9.mem_sudokuScopes_iff] at hs
    rcases hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.row r) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.col k) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩
    · obtain ⟨c', hc's, hc'ne, hcand'⟩ :=
        stalledUnique_no_hidden_single_cand (.blk b) c hcmem v hfree ((candB_iff _ _ _).mpr hcand)
      exact ⟨c', hc's, hc'ne, (candB_iff _ _ _).mp hcand'⟩

/-- Sous-ensembles (listes) d'une liste. -/
def subsetsList {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: t =>
      let r := subsetsList t
      r ++ r.map (a :: ·)

/-- Cellules d'une portée `Scope9`, en liste calculable. -/
def scopeCellsL : Scope9 → List (Fin 81)
  | .row r => (List.finRange 9).map fun k => ⟨r.val * 9 + k.val, by
      have hr := r.isLt; have hk := k.isLt; omega⟩
  | .col k => (List.finRange 9).map fun r => ⟨r.val * 9 + k.val, by
      have hr := r.isLt; have hk := k.isLt; omega⟩
  | .blk b => ((List.finRange 3).flatMap fun i => (List.finRange 3).map fun j =>
      ⟨(b.val / 3 * 3 + i.val) * 9 + (b.val % 3 * 3 + j.val), by
        have hb := b.isLt; have hi := i.isLt; have hj := j.isLt; omega⟩)

def freeCellsL (u : Scope9) : List (Fin 81) :=
  (scopeCellsL u).filter fun c => stalledUniqueState c == none

/-- Prémisses calculables d'un `NakedCombo` sur des listes, cardinal d'abord
    pour court-circuiter l'énumération. -/
def nakedComboL (cells : List (Fin 81)) (vals : List (Fin 9)) : Bool :=
  (cells.length == vals.length)
  && (cells.all fun c => (List.finRange 9).all fun v =>
        !(candB stalledUniqueState c v) || vals.contains v)
  && (vals.all fun v => cells.any fun c => candB stalledUniqueState c v)

/-- Aucune valeur du jeu n'est candidate d'une cellule de la portée hors du
    sous-ensemble. -/
def nakedNonproductiveL (u : Scope9) (cells : List (Fin 81)) (vals : List (Fin 9)) : Bool :=
  (scopeCellsL u).all fun c' =>
    cells.contains c' || (vals.all fun v => !(candB stalledUniqueState c' v))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- **Noyau calculatoire (version `List`).** Sur les 27 portées, tout
    sous-ensemble de cellules libres dont les prémisses calculables d'un
    `NakedCombo` tiennent est non-productif. -/
theorem stalledUnique_naked_combo_nonproductive_kernel_list :
    ∀ u : Scope9,
      (subsetsList (freeCellsL u)).all fun cells =>
        (subsetsList (List.finRange 9)).all fun vals =>
          !nakedComboL cells vals || nakedNonproductiveL u cells vals := by
  decide +revert

/-- `scopeCellsL` énumère exactement `Scope9.cells`. -/
theorem mem_scopeCellsL (u : Scope9) (c : Fin 81) :
    c ∈ scopeCellsL u ↔ c ∈ u.cells := by
  cases u with
  | row r =>
      rw [Scope9.cells, mem_rowCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange] at hc
        obtain ⟨k, _, rfl⟩ := hc
        apply Fin.ext
        simp only [rowOf]
        omega
      · intro hc
        have h : rowOf c = r := hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange]
        refine ⟨⟨c.val % 9, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [rowOf] at h
        have hdiv : c.val / 9 = r.val := by
          have := congrArg Fin.val h
          simpa using this
        show r.val * 9 + c.val % 9 = c.val
        omega
  | col k =>
      rw [Scope9.cells, mem_colCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange] at hc
        obtain ⟨r, _, rfl⟩ := hc
        apply Fin.ext
        simp only [colOf]
        omega
      · intro hc
        have h : colOf c = k := hc
        simp only [scopeCellsL, List.mem_map, List.mem_finRange]
        refine ⟨⟨c.val / 9, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [colOf] at h
        have hmod : c.val % 9 = k.val := by
          have := congrArg Fin.val h
          simpa using this
        show c.val / 9 * 9 + k.val = c.val
        omega
  | blk b =>
      rw [Scope9.cells, mem_blocCells_iff]
      constructor
      · intro hc
        simp only [scopeCellsL, List.mem_flatMap, List.mem_map, List.mem_finRange] at hc
        obtain ⟨i, _, j, _, rfl⟩ := hc
        apply Fin.ext
        simp only [blockOf]
        have hb := b.isLt; have hi := i.isLt; have hj := j.isLt
        omega
      · intro hc
        have h : blockOf c = b := hc
        simp only [scopeCellsL, List.mem_flatMap, List.mem_map, List.mem_finRange]
        refine ⟨⟨(c.val / 9) % 3, by omega⟩, by simp, ⟨c.val % 9 % 3, by omega⟩, by simp, ?_⟩
        apply Fin.ext
        simp only [blockOf] at h
        have hdiv : c.val / 9 / 3 * 3 + c.val % 9 / 3 = b.val := by
          have := congrArg Fin.val h
          simpa using this
        show (b.val / 3 * 3 + (c.val / 9) % 3) * 9 + (b.val % 3 * 3 + c.val % 9 % 3) = c.val
        have hb := b.isLt
        omega

/-- Toute sous-liste apparaît dans l'énumération des sous-listes. -/
theorem mem_subsetsList {α : Type*} {xs l : List α} (h : l.Sublist xs) :
    l ∈ subsetsList xs := by
  induction h with
  | slnil => simp [subsetsList]
  | cons a _ ih => simp only [subsetsList, List.mem_append]; exact Or.inl ih
  | cons_cons a _ ih =>
      simp only [subsetsList, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem scopeCellsL_nodup (u : Scope9) : (scopeCellsL u).Nodup := by
  decide +revert

/-- Sur cet état, un ensemble nu ne retire aucun candidat hors de ses cellules.
    Le pont représente ses cellules et valeurs par des sous-listes filtrées. -/
theorem stalledUnique_no_productive_naked_combo (u : Scope9) {n : ℕ}
    (K : NakedCombo Certificate.sudokuScopes stalledUniqueState u.cells n)
    (c' : Fin 81) (v : Fin 9) (hc' : c' ∈ u.cells) (hnot : c' ∉ K.cells)
    (hv : v ∈ K.vals) :
    ¬ State.Candidate Certificate.sudokuScopes stalledUniqueState c' v := by
  let cs := (freeCellsL u).filter fun c => c ∈ K.cells
  let vs := (List.finRange 9).filter fun v => v ∈ K.vals
  have hcs (c : Fin 81) : c ∈ cs ↔ c ∈ K.cells := by
    simp only [cs, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact And.right
    · intro hc
      refine ⟨?_, hc⟩
      simp only [freeCellsL, List.mem_filter, beq_iff_eq]
      exact ⟨(mem_scopeCellsL u c).mpr (K.cells_mem c hc), K.cells_free c hc⟩
  have hvs (v : Fin 9) : v ∈ vs ↔ v ∈ K.vals := by
    simp [vs]
  have hcs_set : cs.toFinset = K.cells := by
    ext c
    simp [hcs]
  have hvs_set : vs.toFinset = K.vals := by
    ext v
    simp [hvs]
  have hcs_nd : cs.Nodup := by
    exact (List.filter_sublist.trans List.filter_sublist).nodup (scopeCellsL_nodup u)
  have hvs_nd : vs.Nodup := (List.filter_sublist).nodup (List.nodup_finRange 9)
  have hlen : cs.length = vs.length := by
    rw [← List.toFinset_card_of_nodup hcs_nd, ← List.toFinset_card_of_nodup hvs_nd,
      hcs_set, hvs_set, K.cells_card, K.vals_card]
  have hk : nakedComboL cs vs = true := by
    simp only [nakedComboL, Bool.and_eq_true, beq_iff_eq, hlen, true_and]
    constructor
    · apply List.all_eq_true.mpr
      intro c hc
      apply List.all_eq_true.mpr
      intro w hw
      by_cases hwc : candB stalledUniqueState c w = true
      · have hm := K.vals_sub c ((hcs c).mp hc) w ((candB_iff _ _ _).mp hwc)
        simp [hwc, (hvs w).mpr hm]
      · cases hb : candB stalledUniqueState c w <;> simp_all
    · apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨c, hc, hcan⟩ := K.vals_cover w ((hvs w).mp hw)
      exact List.any_eq_true.mpr ⟨c, (hcs c).mpr hc, (candB_iff _ _ _).mpr hcan⟩
  have hcsmem : cs ∈ subsetsList (freeCellsL u) := mem_subsetsList List.filter_sublist
  have hvsmem : vs ∈ subsetsList (List.finRange 9) := mem_subsetsList List.filter_sublist
  have hkernel := stalledUnique_naked_combo_nonproductive_kernel_list u
  have hkernel := (List.all_eq_true.mp hkernel) cs hcsmem
  have hkernel := (List.all_eq_true.mp hkernel) vs hvsmem
  have hn : nakedNonproductiveL u cs vs = true := by simpa [hk] using hkernel
  have hn := (List.all_eq_true.mp hn) c' ((mem_scopeCellsL u c').mpr hc')
  have hnotcs : c' ∉ cs := fun h => hnot ((hcs c').mp h)
  have hvals : (vs.all fun w => !(candB stalledUniqueState c' w)) = true := by
    simpa [nakedNonproductiveL, List.contains_iff_mem, hnotcs] using hn
  have hfalse := (List.all_eq_true.mp hvals) v ((hvs v).mpr hv)
  intro hcand
  have ht := (candB_iff _ _ _).mpr hcand
  simp [ht] at hfalse

end Sudoku
