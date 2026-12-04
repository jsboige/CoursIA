import Mathlib
import Sudoku.Basic

/-!
# Sudoku.State — états partiels, candidats et solutions compatibles

T2 de #29197 (volet 4 de l'EPIC #26242), sous-issue #30515.

Le lake ne disposait d'aucun type pour une grille partiellement remplie : la seule
notion de compatibilité était `AgreesWith` (`Sudoku/Basic.lean`), qui relie une
solution complète à une affectation partielle, sans notion d'état, de candidat ni
d'ensemble de solutions compatibles (écart 1 de #29197). Ce module pose ces
définitions. Elles portent l'énoncé du volet 4 — « chaque élimination ou placement
préserve toutes les solutions compatibles » — qui s'écrira en T3.

Les définitions ne mobilisent que `Sudoku.Basic` : la géométrie concrète du 9×9
(`Sudoku.Certificate`, livrée par T1) n'y intervient pas, et elles valent pour toute
structure de portées.

## Contenu
- `State` : une affectation partielle, une valeur ou `none` par cellule.
- `State.empty` : l'état sans aucune valeur fixée.
- `State.Compatible`, `State.CompatibleSolutions` : les solutions qui respectent
  toutes les valeurs fixées, et leur ensemble.
- `State.HasUniqueSolution` : l'énoncé d'unicité `∃! σ`.
- `State.Candidate` : une valeur possible en une cellule libre, exclue par aucune
  paire fixée.
- `State.Extends` : une extension qui ne retire aucune valeur fixée.

`candidate_of_compatible` relie les deux notions : dans une solution compatible, la
valeur d'une cellule libre est un candidat. Sa preuve emploie `AllDistinctOn` sur la
portée que deux paires partagent.
-/

namespace Sudoku

variable {ι V : Type*}

/-- Un **état** de grille : une valeur fixée (`some v`) ou non (`none`) par cellule. -/
abbrev State (ι V : Type*) := ι → Option V

namespace State

/-- L'état **vide** : aucune valeur fixée. -/
def empty : State ι V := fun _ => none

/-- La solution `σ` est **compatible** avec l'état `st` si c'est une solution et
    qu'elle concorde avec toutes les valeurs fixées de `st`. -/
def Compatible (scopes : Scopes ι) (st : State ι V) (σ : Solution ι V) : Prop :=
  IsSolution scopes σ ∧ AgreesWith σ st

/-- L'ensemble des **solutions compatibles** avec l'état `st`. -/
def CompatibleSolutions (scopes : Scopes ι) (st : State ι V) : Set (Solution ι V) :=
  {σ | Compatible scopes st σ}

/-- L'état `st` admet une **unique** solution compatible : l'énoncé d'unicité
    `∃! σ, Compatible scopes st σ`. -/
def HasUniqueSolution (scopes : Scopes ι) (st : State ι V) : Prop :=
  ∃! σ, Compatible scopes st σ

/-- `v` est un **candidat** pour la cellule `c` dans l'état `st` : `c` n'est pas
    fixée et aucune de ses paires fixées ne porte `v`. -/
def Candidate (scopes : Scopes ι) (st : State ι V) (c : ι) (v : V) : Prop :=
  st c = none ∧ ∀ c', IsPeer scopes c c' → st c' ≠ some v

/-- `st₂` **étend** `st₁` si toute valeur fixée dans `st₁` l'est identiquement dans
    `st₂`. Une suite d'éliminations et de placements produit une telle extension. -/
def Extends (st₁ st₂ : State ι V) : Prop :=
  ∀ c v, st₁ c = some v → st₂ c = some v

/-- Sur l'état vide, la compatibilité se réduit à être une solution. -/
@[simp] theorem compatible_empty {scopes : Scopes ι} {σ : Solution ι V} :
    Compatible scopes (empty : State ι V) σ ↔ IsSolution scopes σ := by
  simp [Compatible, AgreesWith, empty]

/-- Une extension conserve la concordance : si `σ` concorde avec `st₂`, elle concorde
    avec `st₁` dès que `st₂` étend `st₁`. -/
theorem agreesWith_of_extends {st₁ st₂ : State ι V} {σ : Solution ι V}
    (hext : Extends st₁ st₂) (hag : AgreesWith σ st₂) : AgreesWith σ st₁ := by
  intro c v hv
  exact hag c v (hext c v hv)

/-- Une extension ne fait que **retirer** des solutions compatibles : toute solution
    compatible avec l'état étendu était déjà compatible avec l'état de départ. -/
theorem compatible_of_extends {scopes : Scopes ι} {st₁ st₂ : State ι V}
    {σ : Solution ι V} (hext : Extends st₁ st₂) (hc : Compatible scopes st₂ σ) :
    Compatible scopes st₁ σ :=
  ⟨hc.1, agreesWith_of_extends hext hc.2⟩

/-- **La valeur d'une cellule libre dans une solution compatible est un candidat.**
    C'est le pont entre l'état et les candidats : si `σ` est compatible avec `st` et
    que `c` n'est pas fixée, alors `σ c` n'est exclue par aucune paire fixée. -/
theorem candidate_of_compatible {scopes : Scopes ι} {st : State ι V}
    {σ : Solution ι V} (hc : Compatible scopes st σ) {c : ι} (hc_free : st c = none) :
    Candidate scopes st c (σ c) := by
  refine ⟨hc_free, ?_⟩
  intro c' hpeer hsome
  obtain ⟨hne, s, hs, hc_mem, hc'_mem⟩ := hpeer
  have hagree : σ c = σ c' := (hc.2 c' (σ c) hsome).symm
  have had : AllDistinctOn σ s := hc.1 s hs
  exact hne (had hc_mem hc'_mem hagree)

/-- L'unicité s'écrit aussi comme l'existence d'une solution compatible, dont toute
    autre solution compatible est égale. -/
theorem hasUniqueSolution_iff {scopes : Scopes ι} {st : State ι V} :
    HasUniqueSolution scopes st ↔
      ∃ σ, Compatible scopes st σ ∧ ∀ τ, Compatible scopes st τ → τ = σ := by
  constructor
  · rintro ⟨σ, hσ, huniq⟩
    exact ⟨σ, hσ, huniq⟩
  · rintro ⟨σ, hσ, huniq⟩
    exact ⟨σ, hσ, huniq⟩

/-- **Témoin de non-vacuité.** Sur une grille à une cellule et une valeur, l'état vide
    admet une unique solution compatible : la définition `HasUniqueSolution` n'est pas
    vide. C'est un témoin de cohérence, pas un résultat de Sudoku. -/
theorem hasUniqueSolution_one :
    HasUniqueSolution ({(Finset.univ : Finset (Fin 1))} : Scopes (Fin 1))
      (empty : State (Fin 1) (Fin 1)) := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · intro s _ c c' _ _ _
    exact Subsingleton.elim c c'
  · intro c v hv
    cases hv
  · intro τ _
    funext i
    exact Subsingleton.elim (τ i) 0

end State

end Sudoku
