import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Certificate

/-!
# Sudoku.Singles — les deux singles reliés à l'état

T4 de #29197 (volet 4 de l'EPIC #26242), sous-issue #30536.

`Sudoku.Step` (T3) a fourni le cadre : un plateau, un effet, une prémisse
`Justified`, et le lemme `justified_preserves` — une étape justifiée préserve
exactement l'ensemble des solutions compatibles. `Sudoku.Propagation` (T1) avait
prouvé, avant lui, la soundness des deux singles **au niveau d'une solution**
(`naked_single_sound`, `hidden_single_sound`) : leurs prémisses se lisent sur les
valeurs d'une solution, pas sur un jeu de candidats. Entre les deux, une instance
des deux singles **dans le cadre de T3** manquait — c'est ce que ce module pose.

## L'hypothèse manquante

Le solveur Python (`inference_trace.py`) raisonne sur les solutions de l'**énigme** :
celles qui respectent les valeurs posées. Le théorème de T3 raisonne sur les solutions
**du plateau** : celles qui respectent l'état *et* dont chaque valeur figure parmi les
candidats de sa cellule (`Board.Compatible`). Les deux ensembles ne coïncident que si
le jeu de candidats ne perd aucune solution.

Cette condition n'était écrite nulle part. Elle est ici nommée `CandidatesComplete`, et
elle n'est pas décorative : sans elle, la soundness d'un single serait énoncée sur un
ensemble **restreint** de solutions, et une étape justifiable en Lean pourrait être
fausse sur la solution réelle de l'énigme. `candidateBoard_complete` la démontre pour le
jeu de candidats que le code Python calcule, et `compatible_candidateBoard_iff` en tire
l'égalité des deux ensembles.

## Les deux instances

- `naked_single_justified` : une cellule libre dont le jeu de candidats est un
  singleton `{v}` porte obligatoirement `v` ;
- `hidden_single_justified` : une valeur `v` qui n'est candidate que dans une seule
  cellule libre d'une portée pleine la place obligatoirement dans cette cellule.

Les prémisses sont écrites **comme en Python** : l'état (`State.Candidate`), la portée,
la maison pleine. Les corollaires `naked_single_preserves` et
`hidden_single_preserves` instancient l'énoncé du volet 4 sur ces deux règles.

Sur le 9×9 concret, l'hypothèse de maison pleine est une propriété des portées :
`sudokuScopes_full_house` l'établit pour chacune des 27 portées, et
`hidden_single_justified_nine` en tire l'instance du hidden single sur le Sudoku
standard.

## Témoins

`witness_naked_single_not_justified` et `witness_hidden_single_not_justified` montrent
que les prémisses ne sont pas gratuites : sur l'état vide, aucune des deux règles ne
s'applique, et le placement correspondant n'est **pas** justifié.
-/

namespace Sudoku

variable {ι V : Type*}

/-- Le **plateau des candidats** d'un état : la traduction de
    `inference_trace.init_candidates` (Python) et de la mise à jour des candidats par
    `_place` (Python, qui retire la valeur placée des candidats des paires).

    Une nuance : Python vide le jeu de candidats d'une cellule **remplie**, tandis que
    Lean y garde la valeur fixée. La raison est le cadre : `Board.Compatible` exige que
    la valeur d'une solution figure parmi les candidats de sa cellule, y compris pour
    une cellule fixée ; sans la valeur fixée, aucune solution ne serait compatible d'un
    état contenant un indice. Pour une cellule **libre**, les deux formulations
    coïncident : `candidateBoard_cands_free`. -/
def candidateBoard (scopes : Scopes ι) (st : State ι V) : Board ι V :=
  { state := st
    cands := fun c v => st c = some v ∨ State.Candidate scopes st c v }

/-- Sur une cellule libre, le jeu de candidats du plateau est exactement l'ensemble des
    candidats de l'état. -/
theorem candidateBoard_cands_free (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) :
    (candidateBoard scopes st).cands c v ↔ State.Candidate scopes st c v := by
  simp [candidateBoard, hfree]

/-- Sur une cellule fixée, le jeu de candidats ne contient que la valeur fixée. -/
theorem candidateBoard_cands_fixed (scopes : Scopes ι) (st : State ι V) (c : ι) (v w : V)
    (hfix : st c = some w) : (candidateBoard scopes st).cands c v ↔ v = w := by
  simp only [candidateBoard]
  constructor
  · intro h
    rcases h with h | h
    · rw [hfix] at h
      exact Option.some.inj h.symm
    · exact absurd h.1 (by rw [hfix]; simp)
  · intro h
    rw [h]
    exact Or.inl hfix

/-- **L'hypothèse manquante.** Le jeu de candidats du plateau ne **perd** aucune
    solution : toute solution compatible avec l'état prend, en chaque cellule, une
    valeur qui est candidate.

    C'est la condition qui relie la prémisse du code Python — le solveur raisonne sur
    les solutions de l'énigme — à celle du théorème — `Justified` raisonne sur les
    solutions du plateau. Sans elle, les deux ensembles peuvent différer, et la
    soundness d'un single porterait sur un ensemble restreint de solutions. -/
def CandidatesComplete (scopes : Scopes ι) (b : Board ι V) : Prop :=
  ∀ σ, State.Compatible scopes b.state σ → ∀ c, b.cands c (σ c)

/-- Avec l'hypothèse manquante, toute solution compatible avec l'état est compatible
    avec le plateau. -/
theorem compatible_of_candidatesComplete {scopes : Scopes ι} {b : Board ι V}
    {σ : Solution ι V} (hcomplete : CandidatesComplete scopes b)
    (hσ : State.Compatible scopes b.state σ) : Board.Compatible scopes b σ :=
  ⟨hσ, hcomplete σ hσ⟩

/-- **Le jeu de candidats calculé par le code Python ne perd aucune solution.** C'est la
    démonstration de l'hypothèse manquante pour le calcul de `init_candidates` : la
    valeur d'une cellule libre dans une solution compatible n'est exclue par aucune
    paire fixée, donc elle est candidate ; sur une cellule fixée, la solution y prend la
    valeur fixée. -/
theorem candidateBoard_complete (scopes : Scopes ι) (st : State ι V) :
    CandidatesComplete scopes (candidateBoard scopes st) := by
  intro σ hσ c
  simp only [candidateBoard]
  by_cases hfix : st c = none
  · exact Or.inr (State.candidate_of_compatible hσ hfix)
  · cases hc : st c with
    | none => exact absurd hc hfix
    | some w =>
      have hval : σ c = w := hσ.2 c w hc
      exact Or.inl (by rw [hval])

/-- **Le pont.** Pour le plateau des candidats, les solutions compatibles du plateau et
    les solutions compatibles de l'état sont **les mêmes solutions** : c'est ici que la
    prémisse du code Python rejoint celle du théorème. -/
theorem compatible_candidateBoard_iff (scopes : Scopes ι) (st : State ι V)
    (σ : Solution ι V) :
    Board.Compatible scopes (candidateBoard scopes st) σ ↔ State.Compatible scopes st σ :=
  ⟨fun h => h.1,
    fun h => compatible_of_candidatesComplete (candidateBoard_complete scopes st) h⟩

/-- **Instance 1 — le naked single.** Une cellule libre dont le jeu de candidats est le
    singleton `{v}` porte obligatoirement `v` : toute solution compatible la place.

    La prémisse est celle du code Python (`_naked_single` : la cellule est vide et son
    jeu de candidats a un seul élément), écrite comme « `w` est candidate si et
    seulement si `w` est la valeur placée ». -/
theorem naked_single_justified (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) (hsing : ∀ w, State.Candidate scopes st c w ↔ w = v) :
    Justified scopes (candidateBoard scopes st) (Effect.place c v) := by
  apply Justified.place hfree
  intro σ hσ
  exact (hsing (σ c)).mp (State.candidate_of_compatible hσ.1 hfree)

/-- **Instance 2 — le hidden single.** Une valeur `v` qui n'est candidate que dans une
    seule cellule libre d'une portée **pleine maison** la place obligatoirement dans
    cette cellule.

    Les prémisses sont celles du code Python (`_hidden_single` : dans l'unité, `v` n'est
    candidat que dans une seule cellule vide), plus la maison pleine — l'unité porte
    autant de cellules que de valeurs — qui rend l'argument de pigeonhole applicable.

    La preuve est l'argument du « pigeonhole » : dans une portée pleine, toute solution
    porte `v` quelque part. Si c'est en `c`, la conclusion est acquise. Sinon, la cellule
    `c'` qui porte `v` contredit l'une des deux hypothèses : libre, `v` y est candidate,
    ce qui viole l'unicité ; fixée à `v`, elle est paire de `c`, qui ne peut alors pas
    porter `v` comme candidat. -/
theorem hidden_single_justified [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) (s : Finset ι)
    (hfree : st c = none) (hcand : State.Candidate scopes st c v)
    (hs : s ∈ scopes) (hcard : s.card = Fintype.card V) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate scopes st c' v) :
    Justified scopes (candidateBoard scopes st) (Effect.place c v) := by
  apply Justified.place hfree
  intro σ hσ
  have hstate : State.Compatible scopes st σ := hσ.1
  -- Maison pleine : `v` est porté par une cellule de la portée.
  obtain ⟨c', hc's, hc'v⟩ := full_house_present σ s v hcard (hstate.1 s hs)
  by_cases hc'c : c' = c
  · rw [hc'c] at hc'v
    exact hc'v
  · exfalso
    by_cases hfree' : st c' = none
    · -- `c'` est libre : `v` y est candidate, l'unicité est violée.
      have hcand' : State.Candidate scopes st c' v := by
        rw [← hc'v]
        exact State.candidate_of_compatible hstate hfree'
      exact huniq c' hc's hc'c hcand'
    · -- `c'` porte `v` : `c` et `c'` sont paires, ce qui contredit `hcand`.
      have hfix' : st c' = some v := by
        cases hzz : st c' with
        | none => exact absurd hzz hfree'
        | some w => exact congrArg some ((hstate.2 c' w hzz).symm.trans hc'v)
      have hcc : c ≠ c' := fun h => hc'c h.symm
      have hpeer : IsPeer scopes c c' := ⟨hcc, ⟨s, hs, hcmem, hc's⟩⟩
      exact absurd hfix' (hcand.2 c' hpeer)

/-- **Corollaire du volet 4, première instance.** Un naked single justifié préserve
    exactement les solutions compatibles du plateau. -/
theorem naked_single_preserves [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) (hsing : ∀ w, State.Candidate scopes st c w ↔ w = v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.place c v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (naked_single_justified scopes st c v hfree hsing)

/-- **Corollaire du volet 4, seconde instance.** Un hidden single justifié préserve
    exactement les solutions compatibles du plateau. -/
theorem hidden_single_preserves [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) (s : Finset ι)
    (hfree : st c = none) (hcand : State.Candidate scopes st c v)
    (hs : s ∈ scopes) (hcard : s.card = Fintype.card V) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate scopes st c' v) :
    Board.CompatibleSolutions scopes
        (Effect.apply (candidateBoard scopes st) (Effect.place c v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_single_justified scopes st c v s hfree hcand hs hcard hcmem huniq)

/-- Sur le 9×9 concret, l'hypothèse de maison pleine est une propriété des portées :
    chacune des 27 portées compte 9 cellules pour 9 valeurs. -/
theorem sudokuScopes_full_house (s : Finset (Fin 81))
    (hs : s ∈ Certificate.sudokuScopes) : s.card = Fintype.card (Fin 9) := by
  rw [Certificate.sudokuScopes, List.mem_toFinset] at hs
  simpa using Certificate.sudokuScopeList_full_house s hs

/-- **Instance 2 sur le 9×9.** Sur les 27 portées concrètes, l'hypothèse de maison
    pleine est dispensée par la géométrie : le hidden single s'applique à toute portée
    du Sudoku standard. -/
theorem hidden_single_justified_nine (st : State (Fin 81) (Fin 9)) (c : Fin 81)
    (v : Fin 9) (s : Finset (Fin 81)) (hfree : st c = none)
    (hcand : State.Candidate Certificate.sudokuScopes st c v)
    (hs : s ∈ Certificate.sudokuScopes) (hcmem : c ∈ s)
    (huniq : ∀ c' ∈ s, c' ≠ c → ¬ State.Candidate Certificate.sudokuScopes st c' v) :
    Justified Certificate.sudokuScopes (candidateBoard Certificate.sudokuScopes st)
      (Effect.place c v) :=
  hidden_single_justified Certificate.sudokuScopes st c v s hfree hcand hs
    (sudokuScopes_full_house s hs) hcmem huniq

/-- **Témoin négatif, premier single.** Sans la prémisse « un seul candidat », le
    placement n'est pas justifié : sur l'état vide d'une grille sans contrainte, toute
    valeur est candidate partout, et une solution plaçant l'autre valeur est compatible. -/
theorem witness_naked_single_not_justified :
    ¬ Justified (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (Effect.place 0 0) := by
  intro h
  have hcompat : Board.Compatible (∅ : Scopes (Fin 2))
      (candidateBoard (∅ : Scopes (Fin 2)) (State.empty : State (Fin 2) (Fin 2)))
      (fun _ => (1 : Fin 2)) := by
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
  | place _hfree hf =>
      have hval : (1 : Fin 2) = 0 := hf _ hcompat
      exact absurd hval (by decide)

/-- **Témoin négatif, second single.** Sans l'unicité « `v` n'est candidate que dans
    `c` », le placement n'est pas justifié : sur l'état vide d'une portée pleine maison,
    `v` est candidate dans **toute** cellule de la portée, et l'autre permutation est
    une solution compatible. -/
theorem witness_hidden_single_not_justified :
    ¬ Justified ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (candidateBoard ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
        (State.empty : State (Fin 2) (Fin 2)))
      (Effect.place 0 0) := by
  intro h
  have hcompat : Board.Compatible ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (candidateBoard ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
        (State.empty : State (Fin 2) (Fin 2)))
      (fun x => if x = 0 then (1 : Fin 2) else 0) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = Finset.univ := by simpa using hs
      intro c c' _ _ heq
      fin_cases c <;> fin_cases c' <;> simp_all
    · intro c v hv
      change State.empty c = some v at hv
      exact absurd hv (by simp [State.empty])
    · intro c
      refine Or.inr ⟨rfl, ?_⟩
      intro c' _
      simp [State.empty]
  cases h with
  | place _hfree hf =>
      have hval : (1 : Fin 2) = 0 := hf _ hcompat
      exact absurd hval (by decide)

end Sudoku
