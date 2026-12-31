import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Certificate
import Sudoku.TraceCheck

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

Les faits calculatoires passent par `candB` (`Sudoku.TraceCheck`), prouvée
équivalente à `State.Candidate` (`candB_iff`) ; les énoncés exportés sont
écrits avec `State.Candidate`, comme les prémisses des règles.

## Frontière — assumée, pas maquillée

1. **L'unicité n'est pas prouvée en Lean.** La solution témoin est vérifiée
   compatible ; que toute solution compatible soit égale à elle demande un
   comptage de solutions sur 23 cases libres, qui relève d'un moteur de
   recherche formel (suite nommée). L'organe Python
   `scripts/stalled_unique_witness.py` le certifie par comptage borné à 2.
2. **Les six autres familles** (ensembles nus et cachés, candidats
   verrouillés, poissons, ailes) ne sont pas réfutées ici : leurs prémisses
   énumèrent des sous-ensembles de portées. Le candidat de suite est de les
   décider par portées, comme ci-dessus.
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

end Sudoku
