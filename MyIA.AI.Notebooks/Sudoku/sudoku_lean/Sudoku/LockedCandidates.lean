import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles
import Sudoku.Certificate
import Sudoku.HiddenSets

/-!
# Sudoku.LockedCandidates — les candidats verrouillés

T5c de #29197 (volet 4 de l'EPIC #26242), sous-issue #30624.

`Sudoku.HiddenSets` (T5b) a clos la deuxième fournée de T5. Ce module traite la
troisième : les **candidats verrouillés**, que le solveur Python nomme `pointing_pair`
et `locked_claiming` (`inference_trace.py`, lignes 369-398 et 535-570).

## La règle

Deux portées qui se coupent — sur le 9×9, un bloc et une ligne ou une colonne. La
valeur `v` doit apparaître dans la première : une portée pleine maison, où toute
solution est injective, prend chaque valeur exactement une fois. Si toutes ses
positions candidates dans cette portée — les cases libres où `v` survit aux indices —
tombent dans la seconde, alors `v` y est placé, et aucune autre case de la seconde
portée ne peut le porter.

- `pointing_pair` : la valeur est **alignée** dans le bloc — ses positions y sont sur
  une même ligne ou colonne — et elle est retirée du reste de cette ligne ou colonne ;
- `locked_claiming` : la valeur est **réclamée** par un bloc — ses positions sur une
  ligne ou colonne y sont toutes dans un même bloc — et elle est retirée du reste de
  ce bloc.

## Les deux règles n'en font qu'une

Le solveur écrit la règle deux fois parce qu'il énumère les unités dans deux ordres :
le bloc puis la valeur (`_pointing_pair`), la ligne ou la colonne puis la valeur
(`_locked_claiming`). La preuve, elle, est **une**. `Locked` prend deux portées —
`a`, celle où la valeur doit apparaître ; `u`, celle où ses positions sont confinées —
et `locked_elim_justified` ne demande rien de plus. Les deux instances nommées
échangent leurs rôles : c'est le même théorème, lu dans les deux sens.

## La preuve

- `Locked.cell_of` : dans toute solution compatible, la case de `a` qui porte `v` est
  **libre** — une case fixée à `v` épuise les positions candidates et contredit la
  non-vacuité — donc candidate, donc dans les positions ;
- `locked_elim_justified` : les positions sont dans `u` et `σ` est injective sur `u`,
  donc aucune autre case de `u` ne porte `v`. L'élimination est `Justified` au sens de
  T3, sur le plateau des candidats de T4 ;
- la prémisse de **présence** — la valeur doit apparaître dans `a` dans toute solution
  compatible — est celle de l'ensemble caché (T5b) : `hidden_present_of_full_house` la
  dispense dès que `a` est pleine maison, et
  `counterexample_locked_without_presence` montre que sans elle la règle est fausse.

## Ce que la tranche vérifie

- `witness_pointing_fires`, `witness_claiming_fires` : chaque règle justifie une
  élimination **réelle** — la valeur était encore candidate de sa cible ;
- `witness_pointing_spot_not_justified` : la règle ne dit rien d'une **position** — y
  éliminer la valeur n'est pas justifié ;
- `counterexample_locked_without_presence` : sans la présence, un vrai `Locked`
  justifie une élimination fausse ;
- `counterexample_locked_without_confined` : sans le confinement, la variante est
  fausse — toutes les autres prémisses tiennent et l'élimination ne l'est pas ;
- `counterexample_locked_without_spot` : sans la non-vacuité, la variante est fausse —
  la valeur déjà fixée épuise les positions et l'élimination ne l'est pas.
-/

namespace Sudoku

variable {ι V : Type*}

/-- **La prémisse.** Un verrou de la valeur `v` entre deux portées : dans la portée
    `a`, les positions candidates de `v` — les cases libres où `v` survit aux indices —
    sont toutes dans la portée `u`, et il en existe au moins une.

    C'est la traduction commune de `_pointing_pair` et `_locked_claiming` (Python) :
    le bloc et la ligne (ou la colonne) qui se coupent, la valeur et ses positions.
    `spots_iff` porte l'exactitude du relevé — dans `a`, être une position candidate
    de `v`, c'est être dans `spots` —, `confined` le confinement, `nonempty` la
    non-vacuité. La **présence** de `v` dans `a` n'est pas un champ : c'est une
    hypothèse des énoncés, dispensée par la géométrie sur une portée pleine maison. -/
structure Locked (scopes : Scopes ι) (st : State ι V) (a u : Finset ι) (v : V) where
  /-- La portée où la valeur doit apparaître. -/
  a_mem : a ∈ scopes
  /-- La portée où les positions sont confinées. -/
  u_mem : u ∈ scopes
  /-- Les positions candidates de la valeur dans `a`. -/
  spots : Finset ι
  /-- Les positions sont dans la portée `a`. -/
  spots_mem : ∀ c ∈ spots, c ∈ a
  /-- Dans `a`, être une position candidate de la valeur, c'est être dans les
      positions. -/
  spots_iff : ∀ c ∈ a, c ∈ spots ↔ State.Candidate scopes st c v
  /-- **Le confinement** : toutes les positions sont dans `u`. -/
  confined : ∀ c ∈ spots, c ∈ u
  /-- Il y a au moins une position. -/
  nonempty : spots.Nonempty

/-- **Le cœur de la preuve.** Dans toute solution compatible, la case de `a` qui porte
    `v` est une **position** du verrou.

    Une case fixée à `v` ne peut pas être la case cherchée : elle interdit `v` à
    toutes ses voisines de `a` (`Candidate`), donc chaque case de `a` portant `v` —
    libre ou non — n'est pas une position, et `spots_iff` vide `spots`, contredisant
    la non-vacuité. La case cherchée est donc libre, donc candidate (`σ` est
    compatible avec l'état), donc dans les positions. -/
theorem Locked.cell_of {scopes : Scopes ι} {st : State ι V} {a u : Finset ι} {v : V}
    (L : Locked scopes st a u v) (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hpresent : ∃ c ∈ a, σ c = v) : ∃ c ∈ L.spots, σ c = v := by
  obtain ⟨c, hca, hcv⟩ := hpresent
  have hfree : st c = none := by
    cases hst : st c with
    | none => rfl
    | some w =>
        exfalso
        have hw : w = v := (hσ.2 c w hst).symm.trans hcv
        have hstv : st c = some v := by rw [hst, hw]
        have hnone : ∀ c' ∈ a, c' ≠ c → ¬ State.Candidate scopes st c' v := by
          intro c' hca' hne hcand
          exact hcand.2 c ⟨hne, a, L.a_mem, hca', hca⟩ hstv
        have hnoSpot : ¬ L.spots.Nonempty := by
          rintro ⟨c', hc'⟩
          have hcand : State.Candidate scopes st c' v :=
            (L.spots_iff c' (L.spots_mem c' hc')).mp hc'
          by_cases hcc : c' = c
          · rw [hcc] at hcand
            have hnone_c : st c = none := hcand.1
            rw [hstv] at hnone_c
            exact absurd hnone_c (by simp)
          · exact hnone c' (L.spots_mem c' hc') hcc hcand
        exact hnoSpot L.nonempty
  refine ⟨c, (L.spots_iff c hca).mpr ?_, hcv⟩
  rw [← hcv]
  exact State.candidate_of_compatible hσ hfree

/-- **La règle.** Une case de `u` qui n'est pas une position du verrou ne peut pas
    porter `v` : l'élimination y est `Justified`, sur le plateau des candidats. -/
theorem locked_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι} {v : V}
    (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u) (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  apply Justified.elim
  intro σ hσ
  obtain ⟨c, hc, hcv⟩ := L.cell_of σ hσ.1 (hpresent σ hσ.1)
  have hne : c ≠ c' := fun h => hc'not (h ▸ hc)
  intro hval
  exact hne (hσ.1.1 u L.u_mem (L.confined c hc) hc'u (hcv.trans hval.symm))

/-- **Corollaire du volet 4.** Une élimination par candidats verrouillés préserve
    exactement les solutions compatibles du plateau. -/
theorem locked_preserves [DecidableEq ι] {scopes : Scopes ι} {st : State ι V}
    {a u : Finset ι} {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (locked_elim_justified L c' hc'u hc'not hpresent)

/-- **Instance `pointing_pair`** (lignes 369-398 de `inference_trace.py`). La portée
    `a` est le **bloc**, la portée `u` la **ligne ou la colonne** qui le coupe : la
    valeur, alignée dans le bloc, est retirée du reste de la ligne ou de la colonne.
    C'est le cœur générique, les rôles nommés. -/
theorem pointing_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι}
    {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not hpresent

/-- **Instance `locked_claiming`** (lignes 535-570 de `inference_trace.py`). La portée
    `a` est la **ligne ou la colonne**, la portée `u` le **bloc** qui la coupe : la
    valeur, confinée au bloc depuis la ligne ou la colonne, est retirée du reste du
    bloc. Même énoncé, même preuve — les deux règles du solveur sont cette seule
    preuve, lue dans les deux sens. -/
theorem claiming_elim_justified {scopes : Scopes ι} {st : State ι V} {a u : Finset ι}
    {v : V} (L : Locked scopes st a u v) (c' : ι) (hc'u : c' ∈ u)
    (hc'not : c' ∉ L.spots)
    (hpresent : ∀ σ : Solution ι V, State.Compatible scopes st σ → ∃ c ∈ a, σ c = v) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not hpresent

/-- **Sur le 9×9 concret.** Les 27 portées sont pleines maisons
    (`sudokuScopes_full_house`, T4) : la prémisse de présence y est dispensée par la
    géométrie, et la règle s'applique telle quelle. -/
theorem locked_elim_justified_nine (st : State (Fin 81) (Fin 9)) {a u : Finset (Fin 81)}
    {v : Fin 9} (L : Locked Certificate.sudokuScopes st a u v) (c' : Fin 81)
    (hc'u : c' ∈ u) (hc'not : c' ∉ L.spots) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.elim c' v) :=
  locked_elim_justified L c' hc'u hc'not
    (fun σ hσ => hidden_present_of_full_house a L.a_mem (sudokuScopes_full_house a L.a_mem) v σ hσ)

/-! ## Témoins

### Le témoin de non-vacuité

Six cases, trois valeurs. Un bloc `{0, 1, 2}` et une ligne `{1, 2, 3}` — deux portées
pleines maisons qui se coupent en `{1, 2}` — et deux portées de deux cases `{0, 4}` et
`{3, 5}`. La case `4` porte `0`, la case `5` porte `1`. Alors :

- dans le bloc, la valeur `0` n'a de positions candidates qu'en `{1, 2}` — la case
  `0` est exclue par sa paire `4` — et ces positions sont dans la ligne :
  **pointing**, la valeur `0` est retirée de la case `3` de la ligne ;
- dans la ligne, la valeur `1` n'a de positions candidates qu'en `{1, 2}` — la case
  `3` est exclue par sa paire `5` — et ces positions sont dans le bloc : **claiming**,
  la valeur `1` est retirée de la case `0` du bloc.

La même grille nourrit les deux règles avec deux valeurs — chaque valeur a sa paire
fixée qui exclut la case adéquate. Les deux éliminations mordent
(`witness_pointing_mords`, `witness_claiming_mords`), et une solution compatible
(`lock_compatible`) borne l'énoncé : la règle ne dit rien d'une position
(`witness_pointing_spot_not_justified`). Une seule valeur n'aurait pas fait l'affaire :
l'exclusion qui sert le pointing dessert le claiming et réciproquement. -/

/-- Les portées du témoin : un bloc de trois cases, une ligne de trois cases, deux
    paires. -/
def lockScopes : Scopes (Fin 6) :=
  {({0, 1, 2} : Finset (Fin 6)), ({1, 2, 3} : Finset (Fin 6)), ({0, 4} : Finset (Fin 6)),
    ({3, 5} : Finset (Fin 6))}

/-- L'état du témoin : `0` en la case `4`, `1` en la case `5`. -/
def lockState : State (Fin 6) (Fin 3) :=
  fun c => if c = 4 then some 0 else if c = 5 then some 1 else none

/-- Une solution du témoin : `2, 0, 1, 2, 0, 1`. -/
def lockSolution : Solution (Fin 6) (Fin 3) :=
  fun c => if c = 0 then 2 else if c = 1 then 0 else if c = 2 then 1
    else if c = 3 then 2 else if c = 4 then 0 else 1

/-- La case `1` du témoin est candidate pour toute valeur : ses voisines sont toutes
    libres. -/
theorem lock_candidate_one (v : Fin 3) : State.Candidate lockScopes lockState 1 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h1s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- La case `2` du témoin est candidate pour toute valeur : ses voisines sont toutes
    libres. -/
theorem lock_candidate_two (v : Fin 3) : State.Candidate lockScopes lockState 2 v := by
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h2s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- La case `0` du témoin est candidate pour toute valeur autre que `0` : sa voisine
    `4` porte `0`. -/
theorem lock_candidate_zero {v : Fin 3} (hv : v ≠ 0) :
    State.Candidate lockScopes lockState 0 v := by
  have hv' : (0 : Fin 3) ≠ v := fun h => hv h.symm
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h0s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- La case `3` du témoin est candidate pour toute valeur autre que `1` : sa voisine
    `5` porte `1`. -/
theorem lock_candidate_three {v : Fin 3} (hv : v ≠ 1) :
    State.Candidate lockScopes lockState 3 v := by
  have hv' : (1 : Fin 3) ≠ v := fun h => hv h.symm
  refine ⟨rfl, ?_⟩
  intro c' hpeer
  obtain ⟨s, hs, h3s, hc's⟩ := hpeer.2
  have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
      s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
    simpa [lockScopes] using hs
  rcases hmem with rfl | rfl | rfl | rfl <;>
    fin_cases c' <;> simp_all [lockState]

/-- La case `0` du témoin n'est **pas** candidate pour `0` : sa voisine `4`, de la
    paire `{0, 4}`, porte `0`. -/
theorem lock_not_candidate_zero_zero :
    ¬ State.Candidate lockScopes lockState 0 0 := by
  intro h
  have hpeer : IsPeer lockScopes 0 4 :=
    ⟨by decide, ⟨({0, 4} : Finset (Fin 6)), by simp [lockScopes], by simp, by simp⟩⟩
  exact h.2 4 hpeer (by simp [lockState])

/-- La case `3` du témoin n'est **pas** candidate pour `1` : sa voisine `5`, de la
    paire `{3, 5}`, porte `1`. -/
theorem lock_not_candidate_three_one :
    ¬ State.Candidate lockScopes lockState 3 1 := by
  intro h
  have hpeer : IsPeer lockScopes 3 5 :=
    ⟨by decide, ⟨({3, 5} : Finset (Fin 6)), by simp [lockScopes], by simp, by simp⟩⟩
  exact h.2 5 hpeer (by simp [lockState])

/-- La solution du témoin est compatible avec son état. -/
theorem lock_compatible : State.Compatible lockScopes lockState lockSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1, 2} : Finset (Fin 6)) ∨ s = ({1, 2, 3} : Finset (Fin 6)) ∨
        s = ({0, 4} : Finset (Fin 6)) ∨ s = ({3, 5} : Finset (Fin 6)) := by
      simpa [lockScopes] using hs
    rcases hmem with rfl | rfl | rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [lockSolution]
  · intro c v hv
    fin_cases c <;> simp_all [lockState, lockSolution]

/-- Le verrou **pointing** du témoin : dans le bloc `{0, 1, 2}`, la valeur `0` n'a de
    positions candidates qu'en `{1, 2}`, toutes dans la ligne `{1, 2, 3}`. -/
def lockPointing : Locked lockScopes lockState ({0, 1, 2} : Finset (Fin 6))
    ({1, 2, 3} : Finset (Fin 6)) 0 where
  a_mem := by simp [lockScopes]
  u_mem := by simp [lockScopes]
  spots := ({1, 2} : Finset (Fin 6))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by simpa using hc
    rcases hc' with rfl | rfl | rfl
    · simp [lock_not_candidate_zero_zero]
    · simp [lock_candidate_one]
    · simp [lock_candidate_two]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨1, by simp⟩

/-- Le verrou **claiming** du témoin : dans la ligne `{1, 2, 3}`, la valeur `1` n'a de
    positions candidates qu'en `{1, 2}`, toutes dans le bloc `{0, 1, 2}`. -/
def lockClaiming : Locked lockScopes lockState ({1, 2, 3} : Finset (Fin 6))
    ({0, 1, 2} : Finset (Fin 6)) 1 where
  a_mem := by simp [lockScopes]
  u_mem := by simp [lockScopes]
  spots := ({1, 2} : Finset (Fin 6))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 1 ∨ c = 2 ∨ c = 3 := by simpa using hc
    rcases hc' with rfl | rfl | rfl
    · simp [lock_candidate_one]
    · simp [lock_candidate_two]
    · simp [lock_not_candidate_three_one]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨1, by simp⟩

/-- Le bloc du témoin est pleine maison : toute solution compatible y porte chaque
    valeur. -/
theorem lock_present_block (v : Fin 3) (σ : Solution (Fin 6) (Fin 3))
    (hσ : State.Compatible lockScopes lockState σ) :
    ∃ c ∈ ({0, 1, 2} : Finset (Fin 6)), σ c = v :=
  hidden_present_of_full_house ({0, 1, 2} : Finset (Fin 6)) (by simp [lockScopes])
    (by simp) v σ hσ

/-- La ligne du témoin est pleine maison : toute solution compatible y porte chaque
    valeur. -/
theorem lock_present_line (v : Fin 3) (σ : Solution (Fin 6) (Fin 3))
    (hσ : State.Compatible lockScopes lockState σ) :
    ∃ c ∈ ({1, 2, 3} : Finset (Fin 6)), σ c = v :=
  hidden_present_of_full_house ({1, 2, 3} : Finset (Fin 6)) (by simp [lockScopes])
    (by simp) v σ hσ

/-- **Le pointing du témoin justifie une élimination réelle.** Dans le bloc
    `{0, 1, 2}`, la valeur `0` est confinée aux cases `{1, 2}`, dans la ligne : elle
    est retirée de la case `3`.

    Le cas n'est pas dégénéré : la case `3` est **libre** et `0` y est encore
    candidate — voir `witness_pointing_mords`. -/
theorem witness_pointing_fires :
    Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 3 0) :=
  locked_elim_justified lockPointing 3 (by simp) (by simp [lockPointing])
    (lock_present_block 0)

/-- **L'élimination du pointing mord.** La valeur `0` est candidate de la case `3`
    avant l'élimination, et ne l'est plus après : la règle restreint le plateau des
    candidats. -/
theorem witness_pointing_mords :
    (candidateBoard lockScopes lockState).cands 3 0
    ∧ ¬ (Effect.apply (candidateBoard lockScopes lockState)
        (Effect.elim 3 0)).cands 3 0 := by
  constructor
  · exact Or.inr (lock_candidate_three (by decide))
  · simp [Effect.apply_elim]

/-- **Le claiming du témoin justifie une élimination réelle.** Dans la ligne
    `{1, 2, 3}`, la valeur `1` est confinée aux cases `{1, 2}`, dans le bloc : elle
    est retirée de la case `0`.

    Le cas n'est pas dégénéré : la case `0` est **libre** et `1` y est encore
    candidate — voir `witness_claiming_mords`. -/
theorem witness_claiming_fires :
    Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 0 1) :=
  locked_elim_justified lockClaiming 0 (by simp) (by simp [lockClaiming])
    (lock_present_line 1)

/-- **L'élimination du claiming mord.** La valeur `1` est candidate de la case `0`
    avant l'élimination, et ne l'est plus après : la règle restreint le plateau des
    candidats. -/
theorem witness_claiming_mords :
    (candidateBoard lockScopes lockState).cands 0 1
    ∧ ¬ (Effect.apply (candidateBoard lockScopes lockState)
        (Effect.elim 0 1)).cands 0 1 := by
  constructor
  · exact Or.inr (lock_candidate_zero (by decide))
  · simp [Effect.apply_elim]

/-- **La règle ne dit rien d'une position.** La case `1` est une position du verrou
    pointing : la solution compatible du témoin y porte la valeur `0`, et retirer `0`
    de cette case perdrait cette solution. -/
theorem witness_pointing_spot_not_justified :
    ¬ Justified lockScopes (candidateBoard lockScopes lockState) (Effect.elim 1 0) := by
  intro h
  have hcompat : Board.Compatible lockScopes (candidateBoard lockScopes lockState)
      lockSolution :=
    (compatible_candidateBoard_iff lockScopes lockState lockSolution).mpr lock_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-! ### Les contre-exemples des variantes fausses

Trois prémisses structurent `Locked` au-delà de la présence : le confinement, la
non-vacuité, l'exactitude du relevé. Chacune porte sa variante fausse — un contre-
exemple par prémisse, tous construits sur des grilles minimales où les autres
prémisses tiennent. -/

/-- **Sans la présence.** Trois cases, trois valeurs, deux portées : `{0, 1}` — qui
    n'est pas pleine maison — et `{0, 1, 2}`. L'état est vide. Dans `{0, 1}`, la
    valeur `2` n'a de positions candidates qu'en `{0, 1}` : le `Locked` tient, sans
    la présence de `2`, que rien n'oblige dans une portée incomplète. La solution
    `0, 1, 2` — qui porte `2` hors de `{0, 1}` — est compatible, et retirer `2` de
    la case `2` la perdrait. -/
def noPresentScopes : Scopes (Fin 3) :=
  {({0, 1} : Finset (Fin 3)), ({0, 1, 2} : Finset (Fin 3))}

/-- L'état du contre-exemple : vide. -/
def noPresentState : State (Fin 3) (Fin 3) := fun _ => none

/-- Une solution compatible qui porte `2` hors de la portée `{0, 1}` : la portée
    n'étant pas pleine maison, rien ne l'y oblige. -/
def noPresentSolution : Solution (Fin 3) (Fin 3) :=
  fun c => if c = 0 then 0 else if c = 1 then 1 else 2

/-- Sur l'état vide du contre-exemple, toute valeur est candidate partout. -/
theorem noPresent_candidate (c : Fin 3) (v : Fin 3) :
    State.Candidate noPresentScopes noPresentState c v := by
  refine ⟨rfl, ?_⟩
  intro c' _
  simp [noPresentState]

/-- Le verrou du contre-exemple : `{0, 1}` confiné dans `{0, 1, 2}`, sans la
    présence. -/
def noPresentLock : Locked noPresentScopes noPresentState ({0, 1} : Finset (Fin 3))
    ({0, 1, 2} : Finset (Fin 3)) 2 where
  a_mem := by simp [noPresentScopes]
  u_mem := by simp [noPresentScopes]
  spots := ({0, 1} : Finset (Fin 3))
  spots_mem := by
    intro c hc
    fin_cases c <;> simp_all
  spots_iff := by
    intro c hc
    have hc' : c = 0 ∨ c = 1 := by simpa using hc
    rcases hc' with rfl | rfl <;> simp [noPresent_candidate]
  confined := by
    intro c hc
    fin_cases c <;> simp_all
  nonempty := ⟨0, by simp⟩

/-- La solution du contre-exemple est compatible avec son état. -/
theorem noPresent_compatible :
    State.Compatible noPresentScopes noPresentState noPresentSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1} : Finset (Fin 3)) ∨ s = ({0, 1, 2} : Finset (Fin 3)) := by
      simpa [noPresentScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noPresentSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noPresentState]

/-- La valeur `2` n'est **pas** présente dans la portée `{0, 1}` de cette solution :
    la prémisse de présence de `locked_elim_justified` est bien fausse ici. -/
theorem noPresent_present_fails :
    ¬ ∀ σ : Solution (Fin 3) (Fin 3), State.Compatible noPresentScopes noPresentState σ →
      ∃ c ∈ ({0, 1} : Finset (Fin 3)), σ c = 2 := by
  intro h
  obtain ⟨c, hcmem, hcv⟩ := h noPresentSolution noPresent_compatible
  fin_cases c <;> simp_all [noPresentSolution]

/-- **Le contre-exemple.** Sans la maison pleine, un `Locked` véritable justifie une
    élimination fausse : retirer `2` de la case `2` perd la solution compatible
    `0, 1, 2`. La prémisse de présence n'est donc pas décorative. -/
theorem counterexample_locked_without_presence :
    ¬ Justified noPresentScopes (candidateBoard noPresentScopes noPresentState)
      (Effect.elim 2 2) := by
  intro h
  have hcompat : Board.Compatible noPresentScopes
      (candidateBoard noPresentScopes noPresentState) noPresentSolution :=
    (compatible_candidateBoard_iff noPresentScopes noPresentState noPresentSolution).mpr
      noPresent_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **Sans le confinement.** Quatre cases, trois valeurs, deux portées :
    `{0, 1, 2}` — pleine maison — et `{0, 1, 3}`. L'état est vide : dans `{0, 1, 2}`,
    la valeur `0` a pour positions candidates `{0, 1, 2}` tout entier, qui n'est pas
    contenu dans `{0, 1, 3}` — la position `2` s'échappe. La présence tient (maison
    pleine), la non-vacuité tient, et l'élimination de `0` en la case `3` n'est
    pourtant pas justifiée : la solution compatible `1, 2, 0, 0` porte `0` en cette
    case, hors de `{0, 1, 2}`. -/
def noConfineScopes : Scopes (Fin 4) :=
  {({0, 1, 2} : Finset (Fin 4)), ({0, 1, 3} : Finset (Fin 4))}

/-- L'état du contre-exemple : vide. -/
def noConfineState : State (Fin 4) (Fin 3) := fun _ => none

/-- Une solution compatible qui porte `0` hors de la portée `{0, 1, 2}`. -/
def noConfineSolution : Solution (Fin 4) (Fin 3) :=
  fun c => if c = 0 then 1 else if c = 1 then 2 else 0

/-- Sur l'état vide du contre-exemple, toute valeur est candidate partout. -/
theorem noConfine_candidate (c : Fin 4) (v : Fin 3) :
    State.Candidate noConfineScopes noConfineState c v := by
  refine ⟨rfl, ?_⟩
  intro c' _
  simp [noConfineState]

/-- La solution du contre-exemple est compatible avec son état. -/
theorem noConfine_compatible :
    State.Compatible noConfineScopes noConfineState noConfineSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1, 2} : Finset (Fin 4)) ∨ s = ({0, 1, 3} : Finset (Fin 4)) := by
      simpa [noConfineScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noConfineSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noConfineState]

/-- Les prémisses du contre-exemple, hors confinement : la maison pleine sur
    `{0, 1, 2}` — donc la présence —, l'exactitude du relevé (tout l'état étant vide,
    chaque case de la portée est une position), la non-vacuité, et l'appartenance des
    deux portées. Le confinement, lui, échoue : la position `2` n'est pas dans
    `{0, 1, 3}`. -/
theorem noConfine_premises :
    ({0, 1, 2} : Finset (Fin 4)).card = Fintype.card (Fin 3)
    ∧ (∀ c ∈ ({0, 1, 2} : Finset (Fin 4)), State.Candidate noConfineScopes noConfineState c 0)
    ∧ (∀ σ : Solution (Fin 4) (Fin 3), State.Compatible noConfineScopes noConfineState σ →
        ∃ c ∈ ({0, 1, 2} : Finset (Fin 4)), σ c = 0)
    ∧ ¬ (∀ c ∈ ({0, 1, 2} : Finset (Fin 4)), c ∈ ({0, 1, 3} : Finset (Fin 4))) := by
  refine ⟨by simp, fun c _ => noConfine_candidate c 0,
    fun σ hσ => hidden_present_of_full_house ({0, 1, 2} : Finset (Fin 4))
      (by simp [noConfineScopes]) (by simp) 0 σ hσ, ?_⟩
  intro h
  have h2 := h 2 (by simp)
  simp at h2

/-- **Le contre-exemple.** Toutes les prémisses du verrou tiennent hors le
    confinement, et l'élimination n'est pas justifiée : retirer `0` de la case `3`
    perd la solution compatible `1, 2, 0, 0`. Le confinement n'est donc pas
    décoratif. -/
theorem counterexample_locked_without_confined :
    ¬ Justified noConfineScopes (candidateBoard noConfineScopes noConfineState)
      (Effect.elim 3 0) := by
  intro h
  have hcompat : Board.Compatible noConfineScopes
      (candidateBoard noConfineScopes noConfineState) noConfineSolution :=
    (compatible_candidateBoard_iff noConfineScopes noConfineState noConfineSolution).mpr
      noConfine_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

/-- **Sans la non-vacuité.** Quatre cases, deux valeurs, deux portées : `{0, 1}` —
    pleine maison — et `{2, 3}`. La valeur `0` est déjà fixée en la case `0` : dans
    `{0, 1}`, elle n'a **aucune** position candidate — la case `0` est remplie, la
    case `1` est exclue par sa voisine. Les positions sont vides, le confinement est
    vide, la présence tient (maison pleine) — et l'élimination de `0` en la case `2`
    n'est pourtant pas justifiée : la solution compatible `0, 1, 0, 1` la porte en
    cette case. Sans la non-vacuité, la règle éliminerait sur la seule foi d'une
    contrainte épuisée. -/
def noSpotScopes : Scopes (Fin 4) := {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))}

/-- L'état du contre-exemple : `0` en la case `0`. -/
def noSpotState : State (Fin 4) (Fin 2) := fun c => if c = 0 then some 0 else none

/-- Une solution compatible qui porte `0` en la case `2`. -/
def noSpotSolution : Solution (Fin 4) (Fin 2) :=
  fun c => if c = 0 then 0 else if c = 2 then 0 else 1

/-- La case `0` du contre-exemple n'est pas candidate pour `0` : elle est remplie. -/
theorem noSpot_not_candidate_zero : ¬ State.Candidate noSpotScopes noSpotState 0 0 := by
  intro h
  exact absurd h.1 (by simp [noSpotState])

/-- La case `1` du contre-exemple n'est pas candidate pour `0` : sa voisine `0`, de
    la portée `{0, 1}`, porte `0`. -/
theorem noSpot_not_candidate_one : ¬ State.Candidate noSpotScopes noSpotState 1 0 := by
  intro h
  have hpeer : IsPeer noSpotScopes 1 0 :=
    ⟨by decide, ⟨({0, 1} : Finset (Fin 4)), by simp [noSpotScopes], by simp, by simp⟩⟩
  exact h.2 0 hpeer (by simp [noSpotState])

/-- La solution du contre-exemple est compatible avec son état. -/
theorem noSpot_compatible :
    State.Compatible noSpotScopes noSpotState noSpotSolution := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmem : s = ({0, 1} : Finset (Fin 4)) ∨ s = ({2, 3} : Finset (Fin 4)) := by
      simpa [noSpotScopes] using hs
    rcases hmem with rfl | rfl
    all_goals
      intro c c' hc hc' heq
      fin_cases c <;> fin_cases c' <;> simp_all [noSpotSolution]
  · intro c v hv
    fin_cases c <;> simp_all [noSpotState, noSpotSolution]

/-- Les prémisses du contre-exemple, hors non-vacuité : la maison pleine sur
    `{0, 1}` — donc la présence —, l'exactitude du relevé (positions vides, aucune
    case candidate), le confinement vide, et l'appartenance des deux portées. La
    non-vacuité, elle, échoue : il n'y a aucune position. -/
theorem noSpot_premises :
    ({0, 1} : Finset (Fin 4)).card = Fintype.card (Fin 2)
    ∧ (∀ c ∈ ({0, 1} : Finset (Fin 4)),
        (c ∈ (∅ : Finset (Fin 4)) ↔ State.Candidate noSpotScopes noSpotState c 0))
    ∧ (∀ σ : Solution (Fin 4) (Fin 2), State.Compatible noSpotScopes noSpotState σ →
        ∃ c ∈ ({0, 1} : Finset (Fin 4)), σ c = 0) := by
  refine ⟨by simp, ?_,
    fun σ hσ => hidden_present_of_full_house ({0, 1} : Finset (Fin 4))
      (by simp [noSpotScopes]) (by simp) 0 σ hσ⟩
  intro c hc
  have hc' : c = 0 ∨ c = 1 := by simpa using hc
  rcases hc' with rfl | rfl
  · constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      exact (noSpot_not_candidate_zero h).elim
  · constructor
    · intro h
      exact absurd h (by simp)
    · intro h
      exact (noSpot_not_candidate_one h).elim

/-- **Le contre-exemple.** Toutes les prémisses du verrou tiennent hors la
    non-vacuité — les positions sont vides parce que la valeur est déjà fixée — et
    l'élimination n'est pas justifiée : retirer `0` de la case `2` perd la solution
    compatible `0, 1, 0, 1`. La non-vacuité n'est donc pas décorative. -/
theorem counterexample_locked_without_spot :
    ¬ Justified noSpotScopes (candidateBoard noSpotScopes noSpotState)
      (Effect.elim 2 0) := by
  intro h
  have hcompat : Board.Compatible noSpotScopes
      (candidateBoard noSpotScopes noSpotState) noSpotSolution :=
    (compatible_candidateBoard_iff noSpotScopes noSpotState noSpotSolution).mpr
      noSpot_compatible
  cases h with
  | elim hf =>
      have hne := hf _ hcompat
      exact hne (by decide)

end Sudoku
