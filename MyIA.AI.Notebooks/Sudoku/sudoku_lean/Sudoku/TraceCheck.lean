import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Certificate
import Sudoku.Singles
import Sudoku.NakedSets
import Sudoku.HiddenSets
import Sudoku.LockedCandidates
import Sudoku.Fish
import Sudoku.Wings

/-!
# Sudoku.TraceCheck — checker calculable des prémisses d'une étape, rejeu d'une trace

T6 de #29197 (volet 4 de l'EPIC #26242). Le pont de la trace à la preuve : le solveur
Python (`inference_trace.py`) produit une trace d'étapes nommées, T3 (`Sudoku.Step`) a
posé le cadre `Justified`/`TraceJustified`, T4 (`Sudoku.Singles`) et T5 (`Sudoku.NakedSets`,
`Sudoku.HiddenSets`, `Sudoku.LockedCandidates`, `Sudoku.Fish`, `Sudoku.Wings`) ont
prouvé les règles. Il manquait le **calcul** : un prédicat booléen, exécutable par le
noyau, qui accepte ou refuse une étape, puis une trace entière.

## Ce que fournit le module

- `rowOf`, `colOf`, `Scope9` : la géométrie du 9×9 en familles indexées (27 portées :
  ligne, colonne, bloc) ; `Scope9.cells` renvoie à `Certificate.rowCells` et consorts ;
  `mem_rowCells_iff`, `mem_colCells_iff`, `mem_blocCells_iff` relient l'appartenance à la
  ligne, à la colonne, au bloc — `blockOf` est relié pour la première fois (écart 6) ;
  `Scope9.mem_scopes`, `mem_sudokuScopes_iff`, `Scope9.cells_injective` : ces portées
  sont exactement les 27 portées concrètes de `Certificate`, sans doublon ;
- `isPeer9` / `isPeer9_iff` et `candB` / `candB_iff` : le calcul de la paire et du
  candidat **dérivés de l'état** (`State.Candidate`), prouvé égal au prédicat abstrait ;
- `StepCert` : le certificat d'une étape pour les quinze règles prouvées dans le lake —
  chaque constructeur porte les prémisses calculables de sa règle ; `StepCert.effect`
  (l'effet sur le plateau) et `StepCert.next` (l'état après l'étape) ;
- `checkStep` : le prédicat booléen des prémisses d'une étape ; `checkStep_sound` :
  son acceptation **prouve** `Justified` sur le plateau `candidateBoard` ;
- `checkTrace` / `runTrace` : le rejeu d'une liste de certificats depuis un état ;
  `checkTrace_traceJustified`, `checkTrace_equiv_applyAll`, `checkTrace_preserves` : une
  trace acceptée est `TraceJustified` et préserve exactement les solutions compatibles ;
- témoins **décidés par le noyau** (`by decide`, jamais `#eval` — écart 5) : la trace
  réelle `trace_corpus_acceptee` (52 pas sur la ligne 19 de `Puzzles/Sudoku_Easy51.txt`,
  35 naked singles et 17 hidden singles sur ligne, colonne et bloc), la complétude de la
  grille rejouée `trace_corpus_complete`, et deux rejets : `trace_faussee_valeur`
  (dernier placement à une valeur fausse) et `trace_faussee_portee` (hidden single avec
  la mauvaise case dans le bloc).

## Frontière de confiance

Vérifié par le noyau (`decide`, aucun `native_decide`) : les prémisses des **quinze**
règles que le lake prouve — `naked_single`, `hidden_single`, `naked_pair`/`triple`/`quad`
(`StepCert.nakedCombo`), `hidden_pair`/`triple`/`quad` (`StepCert.hiddenCombo`),
`pointing_pair`/`locked_claiming` (`StepCert.locked`), `x_wing`/`swordfish`/`jellyfish`
(`StepCert.fish`), `xy_wing`, `xyz_wing` — lues sur les candidats dérivés de l'état
(`candB`), étape par étape.

Non vérifié, nommé :

1. **La grille de travail du solveur Python.** `inference_trace.py` rétrécit un ensemble
   de candidats au fil des éliminations ; le checker recalcule les candidats depuis
   l'état seul. Mesure (balayage du corpus, générateur hors dépôt) : les 51 grilles
   d'Easy51 sont résolues par les quinze règles, 10 de leurs traces mélangent des
   singles et des règles d'élimination, et leurs 557 pas `naked_single`/`hidden_single`
   comptent 39 pas (31 et 8) qui dépendent d'éliminations antérieures et sont refusés
   par `candB`. Le rejeu accepte donc les traces **sans élimination** ; le rejeu des
   traces mixtes demande des prémisses énoncées sur un plateau arbitraire
   (`Board.cands`), généralisation nommée en suite de #29197.
2. **Les règles hors des quinze prouvées dans le lake** : `unique_rectangle` /
   `hidden_rectangle` (prémisse d'unicité non calculable), les cinq règles de chaîne
   (`skyscraper`, `two_string_kite`, `x_chain`, `remote_pairs`, `simple_coloring`,
   prémisses inductives), et les huit règles sans preuve Lean (`finned_x_wing`,
   `finned_swordfish`, `empty_rectangle`, `avoidable_rectangle`, `bug_plus_one`,
   `xor_coloring`, `xy_chain`, `w_wing`).
3. **La transcription** : la grille et la trace du témoin sont des littéraux du module ;
   que la grille soit la ligne 19 de `Sudoku_Easy51.txt` et la trace celle du solveur
   est constaté par le générateur (hors dépôt), pas prouvé.
4. **Le décompte de la mesure** du point 1 est un constat Python, pas un théorème.

Le jumeau `TraceCheck_en.lean` porte le même code, documenté en anglais.
-/

namespace Sudoku

/-! ## Géométrie calculable du 9×9 -/

/-- La ligne d'une cellule `c` : pour `c.val = r * 9 + k`, rend `r`. -/
def rowOf (c : Fin 81) : Fin 9 := ⟨c.val / 9, by have := c.isLt; omega⟩

/-- La colonne d'une cellule `c` : pour `c.val = r * 9 + k`, rend `k`. -/
def colOf (c : Fin 81) : Fin 9 := ⟨c.val % 9, by have := c.isLt; omega⟩

/-- Les 27 portées du 9×9, indexées par famille (ligne, colonne, bloc) et rang. -/
inductive Scope9 where
  /-- La ligne de rang `r`. -/
  | row (r : Fin 9)
  /-- La colonne de rang `k`. -/
  | col (k : Fin 9)
  /-- Le bloc 3×3 de rang `b`. -/
  | blk (b : Fin 9)
  deriving DecidableEq, Fintype

namespace Scope9

/-- Les cellules d'une portée : `Certificate.rowCells`, `colCells`, `blocCells`. -/
def cells : Scope9 → Finset (Fin 81)
  | .row r => Certificate.rowCells r
  | .col k => Certificate.colCells k
  | .blk b => Certificate.blocCells b

/-- Chaque portée indexée est une portée concrète : `Scope9.cells` atterrit dans les
    27 portées de `Certificate.sudokuScopes`. -/
theorem mem_scopes (u : Scope9) : u.cells ∈ Certificate.sudokuScopes := by
  cases u with
  | row r =>
      change Certificate.rowCells r ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))))
  | col k =>
      change Certificate.colCells k ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
  | blk b =>
      change Certificate.blocCells b ∈ Certificate.sudokuScopes
      rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))

/-- Les portées concrètes sont exactement les cellules des 27 portées indexées. -/
theorem mem_sudokuScopes_iff (s : Finset (Fin 81)) :
    s ∈ Certificate.sudokuScopes ↔
      (∃ r, s = Certificate.rowCells r) ∨ (∃ k, s = Certificate.colCells k) ∨
        ∃ b, s = Certificate.blocCells b := by
  rw [Certificate.sudokuScopes, List.mem_toFinset, Certificate.sudokuScopeList]
  constructor
  · intro h
    -- La liste des portées est `(lignes ++ colonnes) ++ blocs` : deux clivages emboîtés.
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨r, -, hrfl⟩ := List.mem_map.mp h
        exact Or.inl ⟨r, hrfl.symm⟩
      · obtain ⟨k, -, hfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inl ⟨k, hfl.symm⟩)
    · obtain ⟨b, -, hfl⟩ := List.mem_map.mp h
      exact Or.inr (Or.inr ⟨b, hfl.symm⟩)
  · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩)
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))

set_option maxHeartbeats 1000000 in
/-- Deux portées indexées distinctes ont des ensembles de cellules distincts : `cells`
    est injective sur `Scope9`. Les 27 × 27 couples sont décidés par le noyau. -/
theorem cells_injective (a b : Scope9) (h : a.cells = b.cells) : a = b := by
  decide +revert

end Scope9

set_option maxHeartbeats 1000000 in
/-- Appartenance à la ligne `r` : exactement « la ligne de `c` est `r` ». Les 9 × 81
    couples sont décidés par le noyau. -/
theorem mem_rowCells_iff (r : Fin 9) (c : Fin 81) :
    c ∈ Certificate.rowCells r ↔ rowOf c = r := by
  decide +revert

set_option maxHeartbeats 1000000 in
/-- Appartenance à la colonne `k` : exactement « la colonne de `c` est `k` ». -/
theorem mem_colCells_iff (k : Fin 9) (c : Fin 81) :
    c ∈ Certificate.colCells k ↔ colOf c = k := by
  decide +revert

set_option maxHeartbeats 1000000 in
/-- Appartenance au bloc `b` : exactement « `blockOf c = b` ». C'est le lien manquant
    entre la géométrie des blocs de `Certificate` (`blockOf`) et les portées qu'elle
    utilise (écart 6 de #29197). -/
theorem mem_blocCells_iff (b : Fin 9) (c : Fin 81) :
    c ∈ Certificate.blocCells b ↔ blockOf c = b := by
  decide +revert

/-! ## Paire et candidat calculables, dérivés de l'état -/

/-- `isPeer9 c c'` : deux cellules distinctes de la même ligne, de la même colonne ou
    du même bloc. Calculable sur `Fin 81`, sans passer par les portées. -/
def isPeer9 (c c' : Fin 81) : Bool :=
  (c != c') && ((rowOf c == rowOf c') || (colOf c == colOf c') || (blockOf c == blockOf c'))

/-- `isPeer9` est exactement `IsPeer` sur les 27 portées concrètes. -/
theorem isPeer9_iff (c c' : Fin 81) :
    isPeer9 c c' = true ↔ IsPeer Certificate.sudokuScopes c c' := by
  simp only [isPeer9, IsPeer, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    or_assoc]
  constructor
  · rintro ⟨hne, hrow | hcol | hblk⟩
    · exact ⟨hne, Certificate.rowCells (rowOf c'), Scope9.mem_scopes (.row _),
        (mem_rowCells_iff _ _).mpr hrow, (mem_rowCells_iff _ _).mpr rfl⟩
    · exact ⟨hne, Certificate.colCells (colOf c'), Scope9.mem_scopes (.col _),
        (mem_colCells_iff _ _).mpr hcol, (mem_colCells_iff _ _).mpr rfl⟩
    · exact ⟨hne, Certificate.blocCells (blockOf c'), Scope9.mem_scopes (.blk _),
        (mem_blocCells_iff _ _).mpr hblk, (mem_blocCells_iff _ _).mpr rfl⟩
  · rintro ⟨hne, ⟨s, hs, hcs, hc's⟩⟩
    refine ⟨hne, ?_⟩
    rcases Scope9.mem_sudokuScopes_iff s |>.mp hs with ⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (((mem_rowCells_iff r c).mp hcs).trans ((mem_rowCells_iff r c').mp hc's).symm)
    · exact Or.inr (Or.inl (((mem_colCells_iff k c).mp hcs).trans
        ((mem_colCells_iff k c').mp hc's).symm))
    · exact Or.inr (Or.inr (((mem_blocCells_iff b c).mp hcs).trans
        ((mem_blocCells_iff b c').mp hc's).symm))

/-- `candB st c v` : la valeur `v` est un candidat de la cellule `c` **dérivé de l'état**
    — la cellule est vide et aucune de ses 20 paires n'est fixée à `v`. C'est le calcul
    de `State.Candidate`, énumérant `List.finRange 81` (calculable). -/
def candB (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) : Bool :=
  (st c == none) && (List.finRange 81).all fun c' => !isPeer9 c c' || (st c' != some v)

/-- `candB` est exactement `State.Candidate` sur les 27 portées concrètes. -/
theorem candB_iff (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) :
    candB st c v = true ↔ State.Candidate Certificate.sudokuScopes st c v := by
  unfold candB State.Candidate
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hfree, hall⟩
    refine ⟨hfree, ?_⟩
    intro c' hpeer
    have h := hall c' (List.mem_finRange c')
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h
    rcases h with h | h
    · rw [(isPeer9_iff c c').mpr hpeer] at h
      exact Bool.noConfusion h
    · exact h
  · rintro ⟨hfree, hpeer⟩
    refine ⟨hfree, ?_⟩
    intro c' _
    by_cases hp : IsPeer Certificate.sudokuScopes c c'
    · simp only [(isPeer9_iff c c').mpr hp, Bool.not_true, Bool.false_or, bne_iff_ne]
      exact hpeer c' hp
    · have hb : isPeer9 c c' = false := by
        cases h : isPeer9 c c' with
        | true => exact absurd ((isPeer9_iff c c').mp h) hp
        | false => rfl
      simp only [hb, Bool.not_false, Bool.true_or]

/-! ## Le certificat d'une étape -/

/-- Le certificat calculable d'une étape, pour les quinze règles que le lake prouve.
    Chaque constructeur porte les prémisses calculables de sa règle :

    - `nakedSingle c v` : `c` est vide et son unique candidat est `v` ;
    - `hiddenSingle u c v` : dans la portée `u`, `v` n'est candidat qu'en `c`, libre ;
    - `nakedCombo u cells vals c' v` : `cells` (libres, dans `u`) a pour union de
      candidats `vals` (même cardinal) ; `c'`, autre cellule de `u`, élimine `v ∈ vals` ;
    - `hiddenCombo u cells vals c w` : les candidats de `vals` dans `u` sont confinés à
      `cells` (même cardinal, libres), chacun présent ; `c ∈ cells` élimine `w ∉ vals` ;
    - `locked a u v c'` : dans `a`, les positions candidates de `v` sont non vides et
      toutes dans `u` ; `c' ∈ u` hors de ces positions élimine `v` ;
    - `fish bases covers v u c'` : `bases` disjointes, autant de `covers`, positions
      confinées à `covers`, une par base ; `c' ∈ u ∈ covers`, hors position, élimine `v` ;
    - `xyWing pivot wing₁ wing₂ t x y z` / `xyzWing …` : le motif à ailes (pivot paire
      des ailes, `t` paire des ailes — et du pivot pour XYZ) élimine `z` en `t`. -/
inductive StepCert where
  | nakedSingle (c : Fin 81) (v : Fin 9)
  | hiddenSingle (u : Scope9) (c : Fin 81) (v : Fin 9)
  | nakedCombo (u : Scope9) (cells : Finset (Fin 81)) (vals : Finset (Fin 9))
      (c' : Fin 81) (v : Fin 9)
  | hiddenCombo (u : Scope9) (cells : Finset (Fin 81)) (vals : Finset (Fin 9))
      (c : Fin 81) (w : Fin 9)
  | locked (a u : Scope9) (v : Fin 9) (c' : Fin 81)
  | fish (bases covers : Finset Scope9) (v : Fin 9) (u : Scope9) (c' : Fin 81)
  | xyWing (pivot wing₁ wing₂ t : Fin 81) (x y z : Fin 9)
  | xyzWing (pivot wing₁ wing₂ t : Fin 81) (x y z : Fin 9)

/-- L'effet de l'étape sur le plateau : un placement pour les singles, une élimination
    pour toutes les autres règles. -/
def StepCert.effect : StepCert → Effect (Fin 81) (Fin 9)
  | .nakedSingle c v => .place c v
  | .hiddenSingle _ c v => .place c v
  | .nakedCombo _ _ _ c' v => .elim c' v
  | .hiddenCombo _ _ _ c w => .elim c w
  | .locked _ _ v c' => .elim c' v
  | .fish _ _ v _ c' => .elim c' v
  | .xyWing _ _ _ t _ _ z => .elim t z
  | .xyzWing _ _ _ t _ _ z => .elim t z

/-- L'état après l'étape : `setCell` pour un placement, l'état inchangé pour une
    élimination (les candidats sont recalculés depuis l'état par `candB`). -/
def StepCert.next : StepCert → State (Fin 81) (Fin 9) → State (Fin 81) (Fin 9)
  | .nakedSingle c v, st => setCell st c v
  | .hiddenSingle _ c v, st => setCell st c v
  | _, st => st

/-- Pour un placement, l'état suivant est `setCell`. -/
theorem StepCert.next_of_place (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81}
    {v : Fin 9} (he : s.effect = Effect.place c v) : s.next st = setCell st c v := by
  cases s with
  | nakedSingle c' v' =>
      cases he
      rfl
  | hiddenSingle u c' v' =>
      cases he
      rfl
  | _ => simp [StepCert.effect] at he

/-- Pour une élimination, l'état suivant est l'état lui-même. -/
theorem StepCert.next_of_elim (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81}
    {v : Fin 9} (he : s.effect = Effect.elim c v) : s.next st = st := by
  cases s <;> simp [StepCert.effect] at he <;> rfl

/-! ## Le checker d'une étape -/

/-- Naked single : `c` est vide et son unique candidat est `v`. -/
def checkNakedSingle (st : State (Fin 81) (Fin 9)) (c : Fin 81) (v : Fin 9) : Bool :=
  decide (st c = none ∧ ∀ w : Fin 9, candB st c w = true ↔ w = v)

/-- Hidden single : dans la portée `u`, `v` n'est candidat qu'en `c`, qui est libre. -/
def checkHiddenSingle (st : State (Fin 81) (Fin 9)) (u : Scope9) (c : Fin 81) (v : Fin 9) : Bool :=
  decide (st c = none ∧ c ∈ u.cells ∧ candB st c v = true ∧
    ∀ c' ∈ u.cells, c' ≠ c → candB st c' v = false)

/-- Ensemble nu : `cells` (libres, dans `u`) a pour union de candidats `vals`, de même
    cardinal ; `c'`, autre cellule de `u`, élimine `v ∈ vals`. -/
def checkNakedCombo (st : State (Fin 81) (Fin 9)) (u : Scope9) (cells : Finset (Fin 81))
    (vals : Finset (Fin 9)) (c' : Fin 81) (v : Fin 9) : Bool :=
  decide ((∀ c ∈ cells, c ∈ u.cells) ∧ (∀ c ∈ cells, st c = none) ∧
    (∀ c ∈ cells, ∀ w : Fin 9, candB st c w = true → w ∈ vals) ∧
    (∀ w ∈ vals, ∃ c ∈ cells, candB st c w = true) ∧ cells.card = vals.card ∧
    c' ∈ u.cells ∧ c' ∉ cells ∧ v ∈ vals ∧ candB st c' v = true)

/-- Ensemble caché : les candidats de `vals` dans `u` sont confinés à `cells` (libres,
    de même cardinal), chaque valeur y est candidate ; `c ∈ cells` élimine `w ∉ vals`. -/
def checkHiddenCombo (st : State (Fin 81) (Fin 9)) (u : Scope9) (cells : Finset (Fin 81))
    (vals : Finset (Fin 9)) (c : Fin 81) (w : Fin 9) : Bool :=
  decide ((∀ x ∈ cells, x ∈ u.cells ∧ st x = none) ∧
    (∀ v ∈ vals, ∀ x ∈ u.cells, candB st x v = true → x ∈ cells) ∧
    (∀ v ∈ vals, ∃ x ∈ cells, candB st x v = true) ∧ cells.card = vals.card ∧
    c ∈ cells ∧ w ∉ vals ∧ candB st c w = true)

/-- Les positions candidates de `v` dans la portée `a`, dérivées de l'état. -/
def lockedSpots (st : State (Fin 81) (Fin 9)) (a : Scope9) (v : Fin 9) : Finset (Fin 81) :=
  a.cells.filter fun c => candB st c v = true

/-- Candidats verrouillés : les positions de `v` dans `a` sont non vides et toutes dans
    `u` ; `c' ∈ u` hors de ces positions élimine `v`. -/
def checkLocked (st : State (Fin 81) (Fin 9)) (a u : Scope9) (v : Fin 9) (c' : Fin 81) : Bool :=
  decide ((∀ c ∈ lockedSpots st a v, c ∈ u.cells) ∧
    (∃ c ∈ a.cells, candB st c v = true) ∧ c' ∈ u.cells ∧ c' ∉ lockedSpots st a v ∧
    candB st c' v = true)

/-- Fish : `bases` disjointes, autant de `covers`, positions candidates de `v` confinées
    à `covers` et une par base ; `c' ∈ u ∈ covers`, hors position, élimine `v`.

    Un `decide` par prémisse : la synthèse d'instance de la conjonction « bases
    disjointes et positions confinées » échoue, chaque prémisse prise à part se décide. -/
def checkFish (st : State (Fin 81) (Fin 9)) (bases covers : Finset Scope9) (v : Fin 9)
    (u : Scope9) (c' : Fin 81) : Bool :=
  decide (∀ a ∈ bases, ∀ b ∈ bases, a ≠ b → ∀ c ∈ a.cells, c ∉ b.cells) &&
    decide (bases.card = covers.card) &&
    decide (∀ a ∈ bases, ∀ c ∈ a.cells, candB st c v = true → ∃ w ∈ covers, c ∈ w.cells) &&
    decide (∀ a ∈ bases, ∃ c ∈ a.cells, candB st c v = true) &&
    decide (u ∈ covers) && decide (c' ∈ u.cells) &&
    decide (¬ (∃ a ∈ bases, c' ∈ a.cells ∧ candB st c' v = true)) && candB st c' v

/-- XY-Wing : pivot paire des deux ailes, `t` paire des deux ailes ; le pivot porte `x`
    ou `y`, la première aile `x` ou `z`, la seconde `y` ou `z` ; `t` élimine `z`. -/
def checkXYWing (st : State (Fin 81) (Fin 9)) (pivot wing₁ wing₂ t : Fin 81)
    (x y z : Fin 9) : Bool :=
  decide (isPeer9 pivot wing₁ = true ∧ isPeer9 pivot wing₂ = true ∧
    isPeer9 wing₁ t = true ∧ isPeer9 wing₂ t = true ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    candB st pivot x = true ∧ (∀ w : Fin 9, candB st pivot w = true → w = x ∨ w = y) ∧
    candB st wing₁ x = true ∧ (∀ w : Fin 9, candB st wing₁ w = true → w = x ∨ w = z) ∧
    candB st wing₂ y = true ∧ (∀ w : Fin 9, candB st wing₂ w = true → w = y ∨ w = z) ∧
    candB st t z = true)

/-- XYZ-Wing : pivot à trois valeurs `{x, y, z}`, `t` paire du pivot et des deux ailes ;
    `t` élimine `z`. -/
def checkXYZWing (st : State (Fin 81) (Fin 9)) (pivot wing₁ wing₂ t : Fin 81)
    (x y z : Fin 9) : Bool :=
  decide (isPeer9 pivot wing₁ = true ∧ isPeer9 pivot wing₂ = true ∧
    isPeer9 wing₁ t = true ∧ isPeer9 wing₂ t = true ∧ isPeer9 pivot t = true ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    candB st pivot x = true ∧
      (∀ w : Fin 9, candB st pivot w = true → w = x ∨ w = y ∨ w = z) ∧
    candB st wing₁ x = true ∧ (∀ w : Fin 9, candB st wing₁ w = true → w = x ∨ w = z) ∧
    candB st wing₂ y = true ∧ (∀ w : Fin 9, candB st wing₂ w = true → w = y ∨ w = z) ∧
    candB st t z = true)

/-- Le prédicat booléen des prémisses d'une étape : un constructeur, un check. -/
def checkStep (st : State (Fin 81) (Fin 9)) : StepCert → Bool
  | .nakedSingle c v => checkNakedSingle st c v
  | .hiddenSingle u c v => checkHiddenSingle st u c v
  | .nakedCombo u cells vals c' v => checkNakedCombo st u cells vals c' v
  | .hiddenCombo u cells vals c w => checkHiddenCombo st u cells vals c w
  | .locked a u v c' => checkLocked st a u v c'
  | .fish bases covers v u c' => checkFish st bases covers v u c'
  | .xyWing pivot wing₁ wing₂ t x y z => checkXYWing st pivot wing₁ wing₂ t x y z
  | .xyzWing pivot wing₁ wing₂ t x y z => checkXYZWing st pivot wing₁ wing₂ t x y z

/-! ## Soundness du checker d'une étape -/

/-- **Soundness de chaque check.** Si le prédicat booléen accepte l'étape sur l'état
    `st`, alors l'étape est `Justified` (T3) sur le plateau des candidats dérivés de
    l'état (`candidateBoard`), par les théorèmes de T4 et T5. -/
theorem checkStep_sound (st : State (Fin 81) (Fin 9)) (s : StepCert)
    (h : checkStep st s = true) :
    Justified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) s.effect := by
  cases s with
  | nakedSingle c v =>
      simp only [checkStep, checkNakedSingle, decide_eq_true_eq] at h
      obtain ⟨hfree, hsing⟩ := h
      refine naked_single_justified Certificate.sudokuScopes st c v hfree ?_
      intro w
      exact (candB_iff st c w).symm.trans (hsing w)
  | hiddenSingle u c v =>
      simp only [checkStep, checkHiddenSingle, decide_eq_true_eq] at h
      obtain ⟨hfree, hmem, hcand, huniq⟩ := h
      refine hidden_single_justified_nine st c v u.cells hfree ((candB_iff st c v).mp hcand)
        (Scope9.mem_scopes u) hmem ?_
      intro c' hc' hne hcand'
      have hfalse := huniq c' hc' hne
      rw [(candB_iff st c' v).mpr hcand'] at hfalse
      exact Bool.noConfusion hfalse
  | nakedCombo u cells vals c' v =>
      simp only [checkStep, checkNakedCombo, decide_eq_true_eq] at h
      obtain ⟨hmem, hfree, hsub, hcover, hcard, hc'u, hc'not, hv, -⟩ := h
      -- Le combo est passé en littéral : ses projections se réduisent, et l'hypothèse
      -- « `c'` hors des cellules » s'applique telle quelle.
      refine naked_combo_elim_justified (s := u.cells) (n := cells.card)
        { cells := cells
          vals := vals
          cells_mem := hmem
          cells_free := hfree
          vals_sub := fun c hc w hw => hsub c hc w ((candB_iff st c w).mpr hw)
          vals_cover := fun w hw => by
            obtain ⟨c, hc, hcb⟩ := hcover w hw
            exact ⟨c, hc, (candB_iff st c w).mp hcb⟩
          cells_card := rfl
          vals_card := hcard.symm }
        (Scope9.mem_scopes u) c' v hc'u hc'not hv
  | hiddenCombo u cells vals c w =>
      simp only [checkStep, checkHiddenCombo, decide_eq_true_eq] at h
      obtain ⟨hcell, hconf, hcover, hcard, hc, hw, -⟩ := h
      refine hidden_combo_elim_justified_nine st (s := u.cells) (n := cells.card)
        { cells := cells
          vals := vals
          cells_mem := fun x hx => (hcell x hx).1
          cells_free := fun x hx => (hcell x hx).2
          confined := fun v hv x hx hcand => hconf v hv x hx ((candB_iff st x v).mpr hcand)
          vals_cover := fun v hv => by
            obtain ⟨x, hx, hxb⟩ := hcover v hv
            exact ⟨x, hx, (candB_iff st x v).mp hxb⟩
          cells_card := rfl
          vals_card := hcard.symm }
        (Scope9.mem_scopes u) c w hc hw
  | locked a u v c' =>
      simp only [checkStep, checkLocked, decide_eq_true_eq] at h
      obtain ⟨hconf, hne, hc'u, hc'not, -⟩ := h
      refine locked_elim_justified_nine st (a := a.cells) (u := u.cells) (v := v)
        { a_mem := Scope9.mem_scopes a
          u_mem := Scope9.mem_scopes u
          spots := lockedSpots st a v
          spots_mem := fun c hc => (Finset.mem_filter.mp hc).1
          spots_iff := fun c hc => by
            rw [lockedSpots, Finset.mem_filter]
            constructor
            · intro hcand
              exact (candB_iff st c v).mp hcand.2
            · intro hcand
              exact ⟨hc, (candB_iff st c v).mpr hcand⟩
          confined := hconf
          nonempty := by
            obtain ⟨c, hc, hcb⟩ := hne
            exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcb⟩⟩ }
        c' hc'u hc'not
  | fish bases covers v u c' =>
      simp only [checkStep, checkFish, decide_eq_true_eq, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hdisj, hcard⟩, hconf⟩, hne⟩, hu⟩, hc'u⟩, hnot⟩, -⟩ := h
      have hF : Fish Certificate.sudokuScopes st (bases.image Scope9.cells)
          (covers.image Scope9.cells) v :=
        { bases_mem := fun a ha => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            exact Scope9.mem_scopes a₀
          covers_mem := fun w hw => by
            obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hw
            exact Scope9.mem_scopes w₀
          bases_disjoint := fun a ha b hb hne' => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
            have hab : a₀ ≠ b₀ := fun hab => hne' (by rw [hab])
            exact Finset.disjoint_left.mpr (fun x hx hy => hdisj a₀ ha₀ b₀ hb₀ hab x hx hy)
          card_eq := by
            rw [Finset.card_image_of_injective _ (fun a b hab => Scope9.cells_injective a b hab),
              Finset.card_image_of_injective _ (fun a b hab => Scope9.cells_injective a b hab)]
            exact hcard
          confined := fun a ha c hc hcand => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨w, hw, hcw⟩ := hconf a₀ ha₀ c hc ((candB_iff st c v).mpr hcand)
            exact ⟨w.cells, Finset.mem_image.mpr ⟨w, hw, rfl⟩, hcw⟩
          nonempty := fun a ha => by
            obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨c, hc, hcb⟩ := hne a₀ ha₀
            exact ⟨c, hc, (candB_iff st c v).mp hcb⟩ }
      have hspot : ¬ Fish.IsSpot Certificate.sudokuScopes st (bases.image Scope9.cells) v c' := by
        rintro ⟨a, ha, hc'a, hcand⟩
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
        exact hnot ⟨a₀, ha₀, hc'a, (candB_iff st c' v).mpr hcand⟩
      exact fish_elim_justified_nine st hF c' (Finset.mem_image.mpr ⟨u, hu, rfl⟩) hc'u hspot
  | xyWing pivot wing₁ wing₂ t x y z =>
      simp only [checkStep, checkXYWing, decide_eq_true_eq] at h
      obtain ⟨h₁, h₂, h₃, h₄, hxy, hxz, hyz, hpx, hpiv, hw1x, hw1, hw2y, hw2, -⟩ := h
      have hW : XYWing Certificate.sudokuScopes st pivot wing₁ wing₂ x y z :=
        { pivot_peer_wing₁ := (isPeer9_iff _ _).mp h₁
          pivot_peer_wing₂ := (isPeer9_iff _ _).mp h₂
          values_distinct := ⟨hxy, hxz, hyz⟩
          pivot_vals := by
            intro σ hσ
            have hfree : st pivot = none := ((candB_iff st pivot x).mp hpx).1
            exact hpiv (σ pivot) ((candB_iff st pivot (σ pivot)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₁_vals := by
            intro σ hσ
            have hfree : st wing₁ = none := ((candB_iff st wing₁ x).mp hw1x).1
            exact hw1 (σ wing₁) ((candB_iff st wing₁ (σ wing₁)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₂_vals := by
            intro σ hσ
            have hfree : st wing₂ = none := ((candB_iff st wing₂ y).mp hw2y).1
            exact hw2 (σ wing₂) ((candB_iff st wing₂ (σ wing₂)).mpr
              (State.candidate_of_compatible hσ hfree)) }
      exact xy_wing_elim_justified hW t ((isPeer9_iff _ _).mp h₃) ((isPeer9_iff _ _).mp h₄)
  | xyzWing pivot wing₁ wing₂ t x y z =>
      simp only [checkStep, checkXYZWing, decide_eq_true_eq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, hxy, hxz, hyz, hpx, hpiv, hw1x, hw1, hw2y, hw2, -⟩ := h
      have hW : XYZWing Certificate.sudokuScopes st pivot wing₁ wing₂ x y z :=
        { pivot_peer_wing₁ := (isPeer9_iff _ _).mp h₁
          pivot_peer_wing₂ := (isPeer9_iff _ _).mp h₂
          values_distinct := ⟨hxy, hxz, hyz⟩
          pivot_vals := by
            intro σ hσ
            have hfree : st pivot = none := ((candB_iff st pivot x).mp hpx).1
            exact hpiv (σ pivot) ((candB_iff st pivot (σ pivot)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₁_vals := by
            intro σ hσ
            have hfree : st wing₁ = none := ((candB_iff st wing₁ x).mp hw1x).1
            exact hw1 (σ wing₁) ((candB_iff st wing₁ (σ wing₁)).mpr
              (State.candidate_of_compatible hσ hfree))
          wing₂_vals := by
            intro σ hσ
            have hfree : st wing₂ = none := ((candB_iff st wing₂ y).mp hw2y).1
            exact hw2 (σ wing₂) ((candB_iff st wing₂ (σ wing₂)).mpr
              (State.candidate_of_compatible hσ hfree)) }
      exact xyz_wing_elim_justified hW t ((isPeer9_iff _ _).mp h₅) ((isPeer9_iff _ _).mp h₃)
        ((isPeer9_iff _ _).mp h₄)

/-! ## Équivalence de plateaux : le pont entre `Effect.apply` et l'état rejoué -/

namespace Board

/-- Deux plateaux sont **équivalents** quand ils portent le même état et les mêmes
    solutions compatibles. La relation relie le plateau obtenu en appliquant l'effet
    d'une étape sur `candidateBoard st` (qui garde ses candidats et les rétrécit par
    `Effect.apply`) au plateau recalculé depuis l'état (`candidateBoard (s.next st)`). -/
structure Equiv {ι V : Type*} (scopes : Scopes ι) (b₁ b₂ : Board ι V) : Prop where
  /-- Même état. -/
  state_eq : b₁.state = b₂.state
  /-- Mêmes solutions compatibles. -/
  compat_iff : ∀ σ : Solution ι V, Compatible scopes b₁ σ ↔ Compatible scopes b₂ σ

/-- L'équivalence est réflexive. -/
theorem equiv_refl {ι V : Type*} (scopes : Scopes ι) (b : Board ι V) : Equiv scopes b b :=
  ⟨rfl, fun _ => Iff.rfl⟩

/-- L'équivalence est symétrique. -/
theorem equiv_symm {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Equiv scopes b₁ b₂) : Equiv scopes b₂ b₁ :=
  ⟨h.state_eq.symm, fun σ => (h.compat_iff σ).symm⟩

/-- L'équivalence est transitive. -/
theorem equiv_trans {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ b₃ : Board ι V}
    (h₁ : Equiv scopes b₁ b₂) (h₂ : Equiv scopes b₂ b₃) : Equiv scopes b₁ b₃ :=
  ⟨h₁.state_eq.trans h₂.state_eq, fun σ => (h₁.compat_iff σ).trans (h₂.compat_iff σ)⟩

end Board

/-- Une étape justifiée sur `b₁` l'est sur `b₂` quand les plateaux sont équivalents. -/
theorem justified_of_equiv {ι V : Type*} {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Board.Equiv scopes b₁ b₂) {e : Effect ι V} (hj : Justified scopes b₁ e) :
    Justified scopes b₂ e := by
  cases hj with
  | place hfree hforced =>
      exact Justified.place (by rw [← h.state_eq]; exact hfree)
        (fun σ hσ => hforced σ ((h.compat_iff σ).mpr hσ))
  | elim helim =>
      exact Justified.elim (fun σ hσ => helim σ ((h.compat_iff σ).mpr hσ))

/-- Appliquer une étape justifiée à deux plateaux équivalents redonne deux plateaux
    équivalents. -/
theorem equiv_apply_of_justified {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι}
    {b₁ b₂ : Board ι V} (h : Board.Equiv scopes b₁ b₂) {e : Effect ι V}
    (hj : Justified scopes b₁ e) :
    Board.Equiv scopes (Effect.apply b₁ e) (Effect.apply b₂ e) := by
  cases hj with
  | place hfree hforced =>
      refine ⟨?_, fun σ => ?_⟩
      · show setCell b₁.state _ _ = setCell b₂.state _ _
        rw [h.state_eq]
      · rw [Board.compatible_place_iff _ _ _ _ hfree,
          Board.compatible_place_iff _ _ _ _ (by rw [← h.state_eq]; exact hfree),
          h.compat_iff σ]
  | elim helim =>
      refine ⟨h.state_eq, fun σ => ?_⟩
      rw [Board.compatible_elim_iff, Board.compatible_elim_iff, h.compat_iff σ]

/-- Une trace justifiée sur `b₂` l'est sur `b₁` quand les plateaux sont équivalents.
    La récurrence porte sur la liste des effets, les deux plateaux généralisés : le
    premier effet est transporté par `justified_of_equiv`, la suite par l'hypothèse
    de récurrence appliquée aux deux plateaux après l'effet. -/
theorem traceJustified_of_equiv {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι}
    {b₁ b₂ : Board ι V} (h : Board.Equiv scopes b₁ b₂) {es : List (Effect ι V)}
    (ht : TraceJustified scopes b₂ es) : TraceJustified scopes b₁ es := by
  have main : ∀ (es : List (Effect ι V)) (b₁ b₂ : Board ι V), Board.Equiv scopes b₁ b₂ →
      TraceJustified scopes b₂ es → TraceJustified scopes b₁ es := by
    intro es
    induction es with
    | nil => intro b₁ b₂ _ _; exact TraceJustified.nil b₁
    | cons e es ih =>
        intro b₁ b₂ h ht
        cases ht with
        | cons he ht' =>
            have h₁ := justified_of_equiv (Board.equiv_symm h) he
            exact TraceJustified.cons h₁ (ih _ _ (equiv_apply_of_justified h h₁) ht')
  exact main es b₁ b₂ h ht

/-- Rejouer une trace justifiée depuis deux plateaux équivalents donne deux plateaux
    équivalents. -/
theorem equiv_applyAll {ι V : Type*} [DecidableEq ι] {scopes : Scopes ι} {b₁ b₂ : Board ι V}
    (h : Board.Equiv scopes b₁ b₂) {es : List (Effect ι V)} (ht : TraceJustified scopes b₁ es) :
    Board.Equiv scopes (applyAll b₁ es) (applyAll b₂ es) := by
  have main : ∀ (es : List (Effect ι V)) (b₁ b₂ : Board ι V), Board.Equiv scopes b₁ b₂ →
      TraceJustified scopes b₁ es →
      Board.Equiv scopes (applyAll b₁ es) (applyAll b₂ es) := by
    intro es
    induction es with
    | nil => intro b₁ b₂ h _; simpa only [applyAll_nil] using h
    | cons e es ih =>
        intro b₁ b₂ h ht
        cases ht with
        | cons he ht' =>
            rw [applyAll_cons, applyAll_cons]
            exact ih _ _ (equiv_apply_of_justified h he) ht'
  exact main es b₁ b₂ h ht

/-- Pour un placement, le plateau `Effect.apply (candidateBoard st)` et le plateau recalculé
    `candidateBoard (setCell st c v)` sont équivalents : mêmes solutions compatibles. -/
theorem step_equiv_place (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81} {v : Fin 9}
    (he : s.effect = Effect.place c v) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  have hj := checkStep_sound st s h
  rw [he] at hj ⊢
  cases hj with
  | place hfree _ =>
      constructor
      · show setCell st c v = s.next st
        rw [StepCert.next_of_place st he]
      · intro σ
        simp only [Board.compatible_place_iff _ _ _ _ hfree, compatible_candidateBoard_iff,
          StepCert.next_of_place st he, state_compatible_place_iff st c v σ hfree]

/-- Pour une élimination, le plateau `Effect.apply (candidateBoard st)` et le plateau
    recalculé `candidateBoard (s.next st)` (l'état inchangé) sont équivalents. -/
theorem step_equiv_elim (st : State (Fin 81) (Fin 9)) {s : StepCert} {c : Fin 81} {v : Fin 9}
    (he : s.effect = Effect.elim c v) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  have hj := checkStep_sound st s h
  rw [he] at hj ⊢
  cases hj with
  | elim hnot =>
      constructor
      · show st = s.next st
        rw [StepCert.next_of_elim st he]
      · intro σ
        simp only [Board.compatible_elim_iff, compatible_candidateBoard_iff,
          StepCert.next_of_elim st he]
        exact ⟨fun hp => hp.1,
          fun hs => ⟨hs, hnot σ ((compatible_candidateBoard_iff Certificate.sudokuScopes st σ).mpr hs)⟩⟩

/-- **Le pas du pont.** Pour toute étape acceptée par `checkStep`, le plateau
    `candidateBoard st` augmenté de l'effet et le plateau recalculé depuis l'état
    suivant (`candidateBoard (s.next st)`) sont équivalents. -/
theorem step_equiv (st : State (Fin 81) (Fin 9)) (s : StepCert) (h : checkStep st s = true) :
    Board.Equiv Certificate.sudokuScopes
      (Effect.apply (candidateBoard Certificate.sudokuScopes st) s.effect)
      (candidateBoard Certificate.sudokuScopes (s.next st)) := by
  cases s with
  | nakedSingle c v => exact step_equiv_place st rfl h
  | hiddenSingle u c v => exact step_equiv_place st rfl h
  | nakedCombo u cells vals c' v => exact step_equiv_elim st rfl h
  | hiddenCombo u cells vals c w => exact step_equiv_elim st rfl h
  | locked a u v c' => exact step_equiv_elim st rfl h
  | fish bases covers v u c' => exact step_equiv_elim st rfl h
  | xyWing pivot wing₁ wing₂ t x y z => exact step_equiv_elim st rfl h
  | xyzWing pivot wing₁ wing₂ t x y z => exact step_equiv_elim st rfl h

/-! ## Le rejeu d'une trace -/

/-- Le rejeu calculable : l'état après une liste de certificats, `foldl` de `StepCert.next`. -/
def runTrace (st : State (Fin 81) (Fin 9)) (tr : List StepCert) : State (Fin 81) (Fin 9) :=
  tr.foldl (fun st s => s.next st) st

/-- Le checker d'une trace : chaque étape acceptée sur l'état que les précédentes ont
    produit. -/
def checkTrace (st : State (Fin 81) (Fin 9)) : List StepCert → Bool
  | [] => true
  | s :: rest => checkStep st s && checkTrace (s.next st) rest

/-- **Soundness du rejeu.** Une trace acceptée par `checkTrace` depuis `st` est
    `TraceJustified` (T3) sur le plateau `candidateBoard st`. -/
theorem checkTrace_traceJustified (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    TraceJustified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) (tr.map StepCert.effect) := by
  induction tr generalizing st with
  | nil => exact TraceJustified.nil _
  | cons s rest ih =>
      simp only [checkTrace, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      rw [List.map_cons]
      exact TraceJustified.cons (checkStep_sound st s hstep)
        (traceJustified_of_equiv (step_equiv st s hstep) (ih (s.next st) hrest))

/-- **Équivalence du rejeu calculable et du plateau d'effets.** Après une trace acceptée,
    l'état rejoué (`runTrace`) et le plateau obtenu en appliquant les effets à
    `candidateBoard st` (`applyAll`) sont équivalents : mêmes solutions compatibles. -/
theorem checkTrace_equiv_applyAll (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    Board.Equiv Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes (runTrace st tr))
      (applyAll (candidateBoard Certificate.sudokuScopes st) (tr.map StepCert.effect)) := by
  induction tr generalizing st with
  | nil => exact Board.equiv_refl _ _
  | cons s rest ih =>
      simp only [checkTrace, Bool.and_eq_true] at h
      obtain ⟨hstep, hrest⟩ := h
      have hb := step_equiv st s hstep
      have htr := checkTrace_traceJustified (s.next st) rest hrest
      -- La suite est justifiée sur le plateau des candidats de l'état suivant, donc
      -- sur le plateau où l'effet de l'étape vient d'être appliqué (`hb`).
      have htb := traceJustified_of_equiv hb htr
      have h1 := equiv_applyAll hb htb
      have h2 := ih (s.next st) hrest
      rw [List.map_cons, applyAll_cons]
      simp only [runTrace, List.foldl_cons]
      exact Board.equiv_trans h2 (Board.equiv_symm h1)

/-- **Corollaire : une trace acceptée préserve exactement les solutions compatibles.** -/
theorem checkTrace_preserves (st : State (Fin 81) (Fin 9)) (tr : List StepCert)
    (h : checkTrace st tr = true) :
    Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes (runTrace st tr))
      = Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes st) := by
  have hE := checkTrace_equiv_applyAll st tr h
  have hP := traceJustified_preserves (checkTrace_traceJustified st tr h)
  ext σ
  change Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes (runTrace st tr)) σ ↔
    Board.Compatible Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes st) σ
  rw [hE.compat_iff σ]
  exact Set.ext_iff.mp hP σ

/-! ## Témoins concrets, décidés par le noyau

La grille est la **ligne 19** de `MyIA.AI.Notebooks/Sudoku/Puzzles/Sudoku_Easy51.txt`
(`080005000000003457000070809060400903007010500408007020901020000842300000000100080`,
29 indices), en convention `Certificate` : cellule `r * 9 + c`, valeur `v - 1`, `none`
pour une case vide. La trace est celle que `inference_trace.InferenceSolver` produit sur
cette grille restreint aux règles `naked_single` et `hidden_single`, traduite par un
générateur hors dépôt : 52 pas, 35 naked singles et 17 hidden singles (10 blocs,
6 lignes, 1 colonne). La décision est prise par le noyau (`decide`), jamais par
l'évaluateur (`#eval`). -/

/-- La grille témoin : 81 entrées, `none` pour une case vide, `some v` pour la valeur
    codée `v - 1`. -/
def easy51Grid : List (Option (Fin 9)) :=
  [none, some 7, none, none, none, some 4, none, none, none, none, none, none, none, none,
   some 2, some 3, some 4, some 6, none, none, none, none, some 6, none, some 7, none,
   some 8, none, some 5, none, some 3, none, none, some 8, none, some 2, none, none,
   some 6, none, some 0, none, some 4, none, none, some 3, none, some 7, none, none,
   some 6, none, some 1, none, some 8, none, some 0, none, some 1, none, none, none, none,
   some 7, some 3, some 1, some 2, none, none, none, none, none, none, none, none,
   some 0, none, none, none, some 7, none]

/-- L'état initial du témoin : la grille lue par index linéaire. -/
def easy51State (c : Fin 81) : Option (Fin 9) := easy51Grid.getD c.val none

/-- La trace témoin : 52 pas réels du corpus (35 `nakedSingle`, 17 `hiddenSingle`). -/
def easy51Trace : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 0 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 3
  ]

/-- La trace témoin avec un **dernier placement à une valeur fausse** : la cellule 77
    reçoit la valeur codée 4 au lieu de 3. -/
def easy51TraceFausseValeur : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 0 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 4
  ]

/-- La trace témoin avec un **hidden single à la mauvaise case** : au sixième pas, le
    bloc 0 place la valeur codée 6 en case 2 au lieu de la case 0. -/
def easy51TraceFaussePortee : List StepCert :=
  [
  StepCert.nakedSingle 29 4,
  StepCert.nakedSingle 31 7,
  StepCert.nakedSingle 32 1,
  StepCert.nakedSingle 27 0,
  StepCert.nakedSingle 34 6,
  StepCert.hiddenSingle (Scope9.blk 0) 2 6,
  StepCert.hiddenSingle (Scope9.row 1) 10 0,
  StepCert.hiddenSingle (Scope9.blk 1) 12 7,
  StepCert.hiddenSingle (Scope9.row 1) 9 1,
  StepCert.nakedSingle 36 2,
  StepCert.nakedSingle 46 8,
  StepCert.nakedSingle 37 1,
  StepCert.hiddenSingle (Scope9.row 2) 21 1,
  StepCert.hiddenSingle (Scope9.col 8) 44 7,
  StepCert.hiddenSingle (Scope9.blk 5) 43 3,
  StepCert.hiddenSingle (Scope9.blk 4) 49 2,
  StepCert.hiddenSingle (Scope9.blk 4) 48 4,
  StepCert.hiddenSingle (Scope9.blk 7) 59 7,
  StepCert.hiddenSingle (Scope9.row 6) 62 3,
  StepCert.hiddenSingle (Scope9.row 6) 55 4,
  StepCert.nakedSingle 19 2,
  StepCert.nakedSingle 72 5,
  StepCert.nakedSingle 18 4,
  StepCert.nakedSingle 73 6,
  StepCert.nakedSingle 74 2,
  StepCert.nakedSingle 78 1,
  StepCert.nakedSingle 80 4,
  StepCert.hiddenSingle (Scope9.blk 2) 8 1,
  StepCert.hiddenSingle (Scope9.blk 7) 67 4,
  StepCert.hiddenSingle (Scope9.row 7) 69 6,
  StepCert.hiddenSingle (Scope9.blk 7) 57 6,
  StepCert.hiddenSingle (Scope9.blk 1) 23 0,
  StepCert.nakedSingle 25 5,
  StepCert.nakedSingle 20 3,
  StepCert.nakedSingle 61 2,
  StepCert.nakedSingle 7 0,
  StepCert.nakedSingle 6 2,
  StepCert.nakedSingle 60 5,
  StepCert.nakedSingle 51 0,
  StepCert.nakedSingle 53 5,
  StepCert.nakedSingle 70 8,
  StepCert.nakedSingle 68 5,
  StepCert.nakedSingle 41 8,
  StepCert.nakedSingle 39 5,
  StepCert.nakedSingle 3 8,
  StepCert.nakedSingle 2 5,
  StepCert.nakedSingle 4 3,
  StepCert.nakedSingle 11 8,
  StepCert.nakedSingle 13 5,
  StepCert.nakedSingle 71 0,
  StepCert.nakedSingle 76 8,
  StepCert.nakedSingle 77 3
  ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- **Témoin, acceptation.** La trace réelle du corpus est acceptée par le checker :
    décision du noyau. -/
theorem trace_corpus_acceptee : checkTrace easy51State easy51Trace = true := by
  decide

set_option maxHeartbeats 4000000 in
/-- **Le rejeu de la trace témoin aboutit à une grille complète** : aucune cellule n'est
    vide après les 52 placements. Décidé par le noyau. -/
theorem trace_corpus_complete : ∀ c : Fin 81, runTrace easy51State easy51Trace c ≠ none := by
  decide

/-- La trace témoin acceptée est `TraceJustified` sur le plateau des candidats de
    l'état initial : c'est `checkTrace_traceJustified` appliqué au témoin. -/
theorem trace_corpus_traceJustified :
    TraceJustified Certificate.sudokuScopes
      (candidateBoard Certificate.sudokuScopes easy51State)
      (easy51Trace.map StepCert.effect) :=
  checkTrace_traceJustified easy51State easy51Trace trace_corpus_acceptee

/-- La trace témoin acceptée préserve exactement les solutions compatibles de la grille. -/
theorem trace_corpus_preserves :
    Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes (runTrace easy51State easy51Trace))
      = Board.CompatibleSolutions Certificate.sudokuScopes
        (candidateBoard Certificate.sudokuScopes easy51State) :=
  checkTrace_preserves easy51State easy51Trace trace_corpus_acceptee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
/-- **Témoin, rejet par la valeur.** La trace dont le dernier placement porte une
    valeur fausse est rejetée : décision du noyau. -/
theorem trace_faussee_valeur : checkTrace easy51State easy51TraceFausseValeur = false := by
  decide

set_option maxHeartbeats 4000000 in
/-- **Témoin, rejet par la portée.** La trace dont un hidden single vise la mauvaise case
    de son bloc est rejetée : décision du noyau. -/
theorem trace_faussee_portee : checkTrace easy51State easy51TraceFaussePortee = false := by
  decide

end Sudoku
