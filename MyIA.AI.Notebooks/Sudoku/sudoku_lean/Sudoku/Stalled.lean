import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.NakedSets
import Sudoku.HiddenSets
import Sudoku.LockedCandidates
import Sudoku.Fish
import Sudoku.Wings

/-!
# Sudoku.Stalled — un état où le système des règles s'arrête

T7 de #29197 (volet 4 de l'EPIC #26242), étape 2.

T3 (`Sudoku.Step`) a prouvé qu'une étape justifiée préserve exactement les solutions
compatibles, T4/T5 ont prouvé la soundness des règles d'inférence, T6
(`Sudoku.TraceCheck`) a donné le checker calculable. Il restait à montrer que **le
système des règles ne résout pas tout** : un état qui garde une solution compatible
alors qu'aucune règle ne peut le réduire.

## Le témoin

`stalledScopes` : une seule portée, celle des deux cellules ; `stalledState` : l'état
vide (`Fin 2` cellules, `Fin 2` valeurs). Deux solutions compatibles le peuplent —
l'identité `stalledId` et l'échange `stalledSwap` — qui prennent, en chaque cellule,
toutes les valeurs possibles.

## Ce qui est prouvé

- `stalled_system_stops` : l'état admet une solution compatible, et **aucun effet
  n'est justifié** — ni placement (`stalled_no_place`), ni élimination
  (`stalled_no_elim`). Une règle dont la conclusion est un effet `Justified` sur le
  plateau `candidateBoard` ne peut donc pas avoir ses prémisses ici. Les huit
  enveloppes `stalled_no_*` le constatent pour les familles qui portent les quinze
  règles comptées par `rule_class_coverage.py` : naked single, hidden single,
  ensembles nus, ensembles cachés, candidats verrouillés, poissons, XY-Wing, XYZ-Wing.
- `stalled_two_solutions` : les deux solutions compatibles sont distinctes.
  `stalled_not_unique` en tire que l'état témoin n'est pas à solution unique :
  l'hypothèse supplémentaire des règles de rectangle (`Sudoku.Rectangles`, qui
  concluent elles aussi un effet `Justified`) y échoue également.

## Ce qui n'est pas prouvé — la question ouverte

Le témoin a **deux** solutions compatibles : la permutation des valeurs le résout
d'un coup d'œil, donc l'arrêt ne dit rien de la complétude du système. La question
ouverte, assumée par l'inventaire (#29197) et par le README du lake, est de savoir
si le système des règles s'arrête aussi sur un état à solution **unique** — et plus
généralement s'il résout tout état à solution unique. La mesure Python de T7 étape 1
(`rule_class_coverage.py`) en a trouvé 82 sur 186 grilles du pilote (tous à solution
unique, le plus simple à 23 cases vides) ; leur formalisation Lean demande de calculer
les prémisses sur des combinaisons arbitraires de cellules, ce que ce module ne fait
pas. Rien ici ne tranche cette question. La suite est le module
`Sudoku.StalledUnique` : il formalise le plus simple de ces états d'arrêt — un
état 9×9 à solution unique — et refute, par `decide`, les prémisses du naked single
et du hidden single.
-/

namespace Sudoku

/-- Les portées du témoin : une seule portée, celle des deux cellules. -/
def stalledScopes : Scopes (Fin 2) := {Finset.univ}

/-- L'état du témoin : aucune valeur fixée. -/
def stalledState : State (Fin 2) (Fin 2) := State.empty

/-- Première solution compatible : chaque cellule porte sa propre valeur. -/
def stalledId : Solution (Fin 2) (Fin 2) := fun c => c

/-- Seconde solution compatible : l'échange des deux valeurs. -/
def stalledSwap : Solution (Fin 2) (Fin 2) := fun c => c + 1

theorem stalledId_solution : IsSolution stalledScopes stalledId := by
  intro s hs c c' _ _ heq
  simp [stalledScopes] at hs
  subst hs
  exact heq

theorem stalledSwap_solution : IsSolution stalledScopes stalledSwap := by
  intro s hs c c' _ _ heq
  simp [stalledScopes] at hs
  subst hs
  fin_cases c <;> fin_cases c' <;> simp_all [stalledSwap]

/-- Tout état est compatible avec n'importe quelle solution : `stalledState` ne fixe
    aucune valeur. -/
theorem stalledState_agrees (σ : Solution (Fin 2) (Fin 2)) :
    AgreesWith σ stalledState := by
  intro i v hv
  simp [stalledState, State.empty] at hv

theorem stalledId_compatible :
    Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) stalledId :=
  (compatible_candidateBoard_iff stalledScopes stalledState stalledId).mpr
    ⟨stalledId_solution, stalledState_agrees stalledId⟩

theorem stalledSwap_compatible :
    Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) stalledSwap :=
  (compatible_candidateBoard_iff stalledScopes stalledState stalledSwap).mpr
    ⟨stalledSwap_solution, stalledState_agrees stalledSwap⟩

/-- Les deux solutions compatibles diffèrent : le témoin n'est pas à solution unique. -/
theorem stalled_two_solutions :
    ∃ σ τ : Solution (Fin 2) (Fin 2),
      σ ≠ τ ∧
        Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) σ ∧
        Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) τ := by
  refine ⟨stalledId, stalledSwap, ?_, stalledId_compatible, stalledSwap_compatible⟩
  intro h
  have h0 := congrFun h 0
  simp [stalledId, stalledSwap] at h0

/-- L'état témoin n'est pas à solution unique : les règles qui exigent l'unicité
    (`Sudoku.Rectangles`) perdent leur hypothèse. -/
theorem stalled_not_unique : ¬ State.HasUniqueSolution stalledScopes stalledState := by
  intro h
  have h' : ∃! σ : Solution (Fin 2) (Fin 2), State.Compatible stalledScopes stalledState σ := h
  have h1 : State.Compatible stalledScopes stalledState stalledId :=
    (compatible_candidateBoard_iff stalledScopes stalledState stalledId).mp stalledId_compatible
  have h2 : State.Compatible stalledScopes stalledState stalledSwap :=
    (compatible_candidateBoard_iff stalledScopes stalledState stalledSwap).mp
      stalledSwap_compatible
  have hne : stalledId ≠ stalledSwap := by
    intro he
    have h0 := congrFun he 0
    simp [stalledId, stalledSwap] at h0
  exact hne (h'.unique h1 h2)

/-- Aucun placement n'est justifié : l'identité et l'échange sont compatibles et
    donnent à chaque cellule deux valeurs différentes. -/
theorem stalled_no_place (c : Fin 2) (v : Fin 2) :
    ¬ Justified stalledScopes (candidateBoard stalledScopes stalledState) (Effect.place c v) := by
  intro h
  cases h with
  | place _ hf =>
      have h1 := hf stalledId stalledId_compatible
      have h2 := hf stalledSwap stalledSwap_compatible
      have hne : stalledId c ≠ stalledSwap c := by fin_cases c <;> decide
      exact hne (h1.trans h2.symm)

/-- Aucune élimination n'est justifiée : pour toute cellule et toute valeur, l'une des
    deux solutions compatibles porte cette valeur en cette cellule. -/
theorem stalled_no_elim (c : Fin 2) (v : Fin 2) :
    ¬ Justified stalledScopes (candidateBoard stalledScopes stalledState) (Effect.elim c v) := by
  intro h
  cases h with
  | elim hf =>
      fin_cases c <;> fin_cases v
      · exact hf stalledId stalledId_compatible (by decide)
      · exact hf stalledSwap stalledSwap_compatible (by decide)
      · exact hf stalledSwap stalledSwap_compatible (by decide)
      · exact hf stalledId stalledId_compatible (by decide)

/-- **La conclusion de T7** : l'état témoin garde une solution compatible et aucun
    effet n'y est justifié. -/
theorem stalled_system_stops :
    (∃ σ, Board.Compatible stalledScopes (candidateBoard stalledScopes stalledState) σ) ∧
      ∀ e, ¬ Justified stalledScopes
        (candidateBoard stalledScopes stalledState) e := by
  refine ⟨⟨stalledId, stalledId_compatible⟩, ?_⟩
  intro e
  cases e with
  | place c v => exact stalled_no_place c v
  | elim c v => exact stalled_no_elim c v

/-! ## Les quinze règles ne peuvent pas avoir leurs prémisses

Chaque règle du lake conclut un effet `Justified` sur le plateau `candidateBoard`
(T4/T5). Puisque aucun effet n'y est justifié, les prémisses de chacune sont
irréalisables sur le témoin : ces enveloppes le constatent, famille par famille. -/

theorem stalled_no_naked_single (c : Fin 2) (v : Fin 2)
    (hfree : stalledState c = none)
    (hsing : ∀ w, State.Candidate stalledScopes stalledState c w ↔ w = v) : False :=
  stalled_no_place c v (naked_single_justified stalledScopes stalledState c v hfree hsing)

theorem stalled_no_hidden_single (c : Fin 2) (v : Fin 2) (s : Finset (Fin 2))
    (hfree : stalledState c = none) (hcand : State.Candidate stalledScopes stalledState c v)
    (hs : s ∈ stalledScopes) (hcard : s.card = Fintype.card (Fin 2)) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate stalledScopes stalledState c' v) : False :=
  stalled_no_place c v
    (hidden_single_justified stalledScopes stalledState c v s hfree hcand hs hcard hcmem huniq)

theorem stalled_no_naked_combo (s : Finset (Fin 2)) (n : ℕ)
    (K : NakedCombo stalledScopes stalledState s n) (hs : s ∈ stalledScopes)
    (c' : Fin 2) (v : Fin 2) (hc's : c' ∈ s) (hc'not : c' ∉ K.cells) (hv : v ∈ K.vals) :
    False :=
  stalled_no_elim c' v (naked_combo_elim_justified K hs c' v hc's hc'not hv)

theorem stalled_no_hidden_combo (s : Finset (Fin 2)) (n : ℕ)
    (K : HiddenCombo stalledScopes stalledState s n) (hs : s ∈ stalledScopes)
    (c : Fin 2) (w : Fin 2) (hc : c ∈ K.cells) (hw : w ∉ K.vals)
    (hpresent : ∀ v ∈ K.vals, ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ → ∃ c ∈ s, σ c = v) : False :=
  stalled_no_elim c w (hidden_combo_elim_justified K hs c w hc hw hpresent)

theorem stalled_no_locked (a u : Finset (Fin 2)) (v : Fin 2)
    (L : Locked stalledScopes stalledState a u v) (c' : Fin 2) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ → ∃ c ∈ a, σ c = v) : False :=
  stalled_no_elim c' v (locked_elim_justified L c' hc'u hc'not hpresent)

theorem stalled_no_fish (bases covers : Finset (Finset (Fin 2))) (v : Fin 2)
    (F : Fish stalledScopes stalledState bases covers v) (c' : Fin 2) {u : Finset (Fin 2)}
    (hu : u ∈ covers) (hc'u : c' ∈ u)
    (hc'not : ¬ Fish.IsSpot stalledScopes stalledState bases v c')
    (hpresent : ∀ σ : Solution (Fin 2) (Fin 2),
      State.Compatible stalledScopes stalledState σ →
        ∀ a ∈ bases, ∃ c ∈ a, σ c = v) : False :=
  stalled_no_elim c' v (fish_elim_justified F c' hu hc'u hc'not hpresent)

theorem stalled_no_xy_wing {pivot wing₁ wing₂ : Fin 2} {x y z : Fin 2}
    (W : XYWing stalledScopes stalledState pivot wing₁ wing₂ x y z)
    (t : Fin 2) (ht₁ : IsPeer stalledScopes wing₁ t) (ht₂ : IsPeer stalledScopes wing₂ t) :
    False :=
  stalled_no_elim t z (xy_wing_elim_justified W t ht₁ ht₂)

theorem stalled_no_xyz_wing {pivot wing₁ wing₂ : Fin 2} {x y z : Fin 2}
    (W : XYZWing stalledScopes stalledState pivot wing₁ wing₂ x y z)
    (t : Fin 2) (ht_p : IsPeer stalledScopes pivot t)
    (ht₁ : IsPeer stalledScopes wing₁ t) (ht₂ : IsPeer stalledScopes wing₂ t) : False :=
  stalled_no_elim t z (xyz_wing_elim_justified W t ht_p ht₁ ht₂)

end Sudoku
