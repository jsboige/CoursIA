import Mathlib
import Sudoku.Basic
import Sudoku.State

/-!
# Sudoku.Step — étapes d'inférence justifiées et préservation des solutions

T3 de #29197 (volet 4 de l'EPIC #26242).

`Sudoku.State` (T2) a posé l'état, les candidats et la compatibilité avec un état. Il
manquait le maillon que le volet 4 nomme : « chaque élimination ou placement préserve
toutes les solutions compatibles ». Ce module le fournit **une fois** pour toutes les
règles, au lieu de le répéter règle par règle.

## Ce que ce module formalise

`inference_trace.Step` (Python) porte une règle nommée et deux listes d'effets,
`placements` et `eliminations`, sur la paire `grid`/`cands`. Ici :

- `Cands` et `Board` : les candidats, et le plateau qui les porte avec l'état ;
- `Board.Compatible` : une solution compatible est une solution concordante dont chaque
  valeur appartient aux candidats de sa cellule ;
- `Effect` : un **placement** (fixer une valeur) ou une **élimination** (retirer un candidat) ;
- `Effect.apply` : l'effet d'un placement, puis celui d'une élimination ;
- `Justified` : la prémisse d'une étape — un placement **forcé** (toute solution
  compatible porte déjà cette valeur) ou une élimination **exclue** (aucune solution
  compatible ne porte cette valeur).

Les candidats sont portés comme **prédicat** (`ι → V → Prop`) et non comme `Finset` : le
côté Lean ne calcule rien, la forme extensionnelle suffit et évite toute décidabilité sur
les valeurs. Le côté Python garde ses ensembles, dont il a besoin pour choisir une règle.

## Résultat

- `compatible_place_iff`, `compatible_elim_iff` : ce que chaque effet fait à la
  compatibilité, exactement ;
- `justified_preserves` : **une étape justifiée préserve exactement l'ensemble des
  solutions compatibles** — une égalité d'ensembles, pas une inclusion : aucune solution
  n'est ni perdue ni créée ;
- `traceJustified_preserves` : la même chose par induction sur une trace, donc pour une
  suite finie d'étapes.

## Témoins

La prémisse n'est ni vide ni gratuite :

- `witness_place_fin_one` : sur une grille à une cellule, le placement de l'unique valeur
  est justifié ;
- `witness_place_fin_two_not_justified` : sur une grille à deux cellules, placer `1` en la
  première n'est **pas** justifié (la permutation des deux valeurs est une autre solution
  compatible). La justification est donc une vraie condition.

Le champ `rule` nomme la provenance d'une étape dans une trace (`inference_trace.py`) et ne
porte aucune preuve : les noms de `InferenceSolver.RULE_ORDER` sont des étiquettes, la
justification est mathématique et ne dépend pas du nom.
-/

namespace Sudoku

variable {ι V : Type*}

-- Seule décidabilité requise : l'égalité des **indices**, jamais celle des valeurs.
variable [DecidableEq ι]

/-- L'ensemble des **candidats**, sous forme extensionnelle : la valeur `v` est possible en
    la cellule `c`. -/
abbrev Cands (ι V : Type*) := ι → V → Prop

/-- Écrire `v` en la cellule `c` et ne rien changer ailleurs. Défini ici plutôt que par
    `Function.update` pour disposer de ses deux équations sans `if` dépendant. -/
def setCell (st : State ι V) (c : ι) (v : V) : State ι V :=
  fun c' => if c' = c then some v else st c'

theorem setCell_self (st : State ι V) (c : ι) (v : V) : setCell st c v c = some v := by
  simp [setCell]

theorem setCell_of_ne (st : State ι V) (c : ι) (v : V) {c' : ι} (h : c' ≠ c) :
    setCell st c v c' = st c' := by
  simp [setCell, h]

/-- Un **plateau** : les valeurs fixées et les candidats de chaque cellule. C'est la paire
    que `inference_trace.py` transporte (`grid` et `cands`). -/
structure Board (ι V : Type*) where
  /-- Les valeurs fixées. -/
  state : State ι V
  /-- Les candidats, sous forme extensionnelle. -/
  cands : Cands ι V

namespace Board

/-- Le plateau **vide** : aucune valeur fixée, toute valeur candidate partout. -/
def empty : Board ι V :=
  { state := State.empty, cands := fun _ _ => True }

/-- La solution `σ` est **compatible** avec le plateau `b` si elle est compatible avec son
    état et prend chaque valeur dans les candidats de sa cellule. -/
def Compatible (scopes : Scopes ι) (b : Board ι V) (σ : Solution ι V) : Prop :=
  State.Compatible scopes b.state σ ∧ ∀ c, b.cands c (σ c)

/-- L'ensemble des **solutions compatibles** d'un plateau. -/
def CompatibleSolutions (scopes : Scopes ι) (b : Board ι V) : Set (Solution ι V) :=
  {σ | Compatible scopes b σ}

end Board

/-- L'effet d'une étape : une valeur **placée** ou un candidat **éliminé**. -/
inductive Effect (ι V : Type*) where
  /-- Fixer la valeur `value` en la cellule `cell`. -/
  | place (cell : ι) (value : V)
  /-- Retirer la valeur `value` des candidats de la cellule `cell`. -/
  | elim (cell : ι) (value : V)

/-- Une **étape** d'inférence : la règle nommée qui la fonde et son effet. Le nom vient de
    `inference_trace.InferenceSolver.RULE_ORDER` ; il sert de provenance, jamais de preuve. -/
structure Step (ι V : Type*) where
  /-- Nom de la règle qui fonde l'étape. -/
  rule : String
  /-- Ce que l'étape change. -/
  effect : Effect ι V

namespace Effect

/-- Applique un effet à un plateau. Un placement fixe la valeur en sa cellule et laisse les
    candidats inchangés ; une élimination retire la valeur des candidats de sa cellule et
    laisse l'état inchangé. L'élimination s'écrit sans décidabilité sur les valeurs : « `v`
    n'est plus candidat en `c` » devient « `v` n'est candidat en `c'` que si `c' ≠ c` ou
    `v ≠ w` ». -/
def apply (b : Board ι V) : Effect ι V → Board ι V
  | .place c v => { state := setCell b.state c v, cands := b.cands }
  | .elim c v =>
      { state := b.state, cands := fun c' w => b.cands c' w ∧ (c' = c → w ≠ v) }

@[simp] theorem apply_place (b : Board ι V) (c : ι) (v : V) :
    apply b (.place c v) = { state := setCell b.state c v, cands := b.cands } := rfl

@[simp] theorem apply_elim (b : Board ι V) (c : ι) (v : V) :
    apply b (.elim c v)
      = { state := b.state, cands := fun c' w => b.cands c' w ∧ (c' = c → w ≠ v) } := rfl

end Effect

/-- Concordance après un placement : **si la cellule `c` est vide**, placer `v` en `c` ajoute
    exactement l'exigence « `σ c = v` » à la concordance avec l'état de départ.

    La précondition `st c = none` est réelle, pas technique : écrire une valeur dans une
    cellule déjà remplie par une **autre** valeur ne préserve pas les solutions — aucune ne
    satisfait les deux états, et l'équivalence tombe. Un placement n'est donc admissible que
    sur une cellule vide, ce que porte `Justified.place`. -/
theorem agree_place_iff (σ : Solution ι V) (st : State ι V) (c : ι) (v : V)
    (hfree : st c = none) :
    AgreesWith σ (setCell st c v) ↔ AgreesWith σ st ∧ σ c = v := by
  unfold AgreesWith
  constructor
  · intro hag
    refine ⟨?_, ?_⟩
    · intro c' w hw
      by_cases h : c' = c
      · rw [h] at hw
        rw [hfree] at hw
        exact absurd hw (by simp)
      · have hcell : setCell st c v c' = some w := by
          rw [setCell_of_ne st c v h]
          exact hw
        exact hag c' w hcell
    · exact hag c v (by simp [setCell])
  · rintro ⟨hst, hcv⟩ c' w hw
    by_cases h : c' = c
    · have hcell : some v = some w := by simpa [setCell, h] using hw
      have hwv : w = v := (Option.some.inj hcell).symm
      rw [hwv, h]
      exact hcv
    · have hcell : st c' = some w := by
        rw [setCell_of_ne st c v h] at hw
        exact hw
      exact hst c' w hcell

/-- Ce qu'un **placement** fait à la compatibilité d'un **état**, sous la précondition que la
    cellule écrite est vide. -/
theorem state_compatible_place_iff {scopes : Scopes ι} (st : State ι V) (c : ι) (v : V)
    (σ : Solution ι V) (hfree : st c = none) :
    State.Compatible scopes (setCell st c v) σ ↔ State.Compatible scopes st σ ∧ σ c = v := by
  simp only [State.Compatible]
  rw [agree_place_iff σ st c v hfree]
  constructor
  · rintro ⟨hsol, hag, hcv⟩
    exact ⟨⟨hsol, hag⟩, hcv⟩
  · rintro ⟨⟨hsol, hag⟩, hcv⟩
    exact ⟨hsol, hag, hcv⟩

namespace Board

/-- Ce qu'un **placement** fait à la compatibilité, sous la précondition que la cellule écrite
    est vide : la solution reste compatible avec le plateau de départ et prend la valeur
    placée. -/
theorem compatible_place_iff {scopes : Scopes ι} (b : Board ι V) (c : ι) (v : V)
    (σ : Solution ι V) (hfree : b.state c = none) :
    Compatible scopes (Effect.apply b (.place c v)) σ ↔ Compatible scopes b σ ∧ σ c = v := by
  simp only [Effect.apply_place, Compatible]
  rw [state_compatible_place_iff b.state c v σ hfree]
  tauto

/-- Ce qu'une **élimination** fait à la compatibilité : la solution reste compatible avec le
    plateau de départ et évite la valeur éliminée. -/
theorem compatible_elim_iff {scopes : Scopes ι} (b : Board ι V) (c : ι) (v : V)
    (σ : Solution ι V) :
    Compatible scopes (Effect.apply b (.elim c v)) σ ↔ Compatible scopes b σ ∧ σ c ≠ v := by
  simp only [Effect.apply_elim, Compatible]
  constructor
  · rintro ⟨hstate, hcand⟩
    exact ⟨⟨hstate, fun c' => (hcand c').1⟩, (hcand c).2 rfl⟩
  · rintro ⟨⟨hstate, hcand⟩, hnot⟩
    refine ⟨hstate, fun c' => ⟨hcand c', ?_⟩⟩
    intro h
    rw [h]
    exact hnot

end Board

/-- Une étape est **justifiée** par le plateau courant quand son effet préserve la vérité du
    plateau : un placement **forcé** (toute solution compatible porte déjà cette valeur) ou
    une élimination **exclue** (aucune solution compatible ne porte cette valeur). -/
inductive Justified (scopes : Scopes ι) (b : Board ι V) : Effect ι V → Prop where
  /-- Placement forcé : la cellule est vide et toutes les solutions compatibles portent déjà
      `v` en `c`. L'écriture d'une cellule déjà remplie n'est pas un placement admissible. -/
  | place {c : ι} {v : V} (hfree : b.state c = none)
      (h : ∀ σ, Board.Compatible scopes b σ → σ c = v) :
      Justified scopes b (.place c v)
  /-- Élimination exclue : aucune solution compatible ne porte `v` en `c`. -/
  | elim {c : ι} {v : V} (h : ∀ σ, Board.Compatible scopes b σ → σ c ≠ v) :
      Justified scopes b (.elim c v)

/-- **Le résultat du volet 4.** Une étape justifiée préserve **exactement** l'ensemble des
    solutions compatibles : ce n'est pas une inclusion, aucune solution n'est perdue ni
    créée. Le lemme est prouvé une fois, pour toutes les règles à la fois. -/
theorem justified_preserves {scopes : Scopes ι} {b : Board ι V} {e : Effect ι V}
    (h : Justified scopes b e) :
    Board.CompatibleSolutions scopes (Effect.apply b e) = Board.CompatibleSolutions scopes b := by
  cases h with
  | place hfree h =>
      apply Set.ext
      intro σ
      change Board.Compatible scopes (Effect.apply b (Effect.place _ _)) σ ↔
        Board.Compatible scopes b σ
      rw [Board.compatible_place_iff _ _ _ _ hfree]
      exact ⟨fun hp => hp.1, fun hb => ⟨hb, h σ hb⟩⟩
  | elim h =>
      apply Set.ext
      intro σ
      change Board.Compatible scopes (Effect.apply b (Effect.elim _ _)) σ ↔
        Board.Compatible scopes b σ
      rw [Board.compatible_elim_iff]
      exact ⟨fun hp => hp.1, fun hb => ⟨hb, h σ hb⟩⟩

/-- Applique une suite d'effets, de gauche à droite : l'état après la trace. -/
def applyAll (b : Board ι V) (es : List (Effect ι V)) : Board ι V :=
  es.foldl (fun b e => Effect.apply b e) b

@[simp] theorem applyAll_nil (b : Board ι V) : applyAll b [] = b := rfl

theorem applyAll_cons (b : Board ι V) (e : Effect ι V) (es : List (Effect ι V)) :
    applyAll b (e :: es) = applyAll (Effect.apply b e) es := rfl

/-- Une **trace** est justifiée quand chaque étape est justifiée par le plateau que les
    étapes précédentes ont produit. -/
inductive TraceJustified (scopes : Scopes ι) : Board ι V → List (Effect ι V) → Prop where
  /-- La trace vide est justifiée. -/
  | nil (b : Board ι V) : TraceJustified scopes b []
  /-- Une étape justifiée suivie d'une trace justifiée depuis le plateau qu'elle produit. -/
  | cons {b : Board ι V} {e : Effect ι V} {es : List (Effect ι V)}
      (he : Justified scopes b e) (ht : TraceJustified scopes (Effect.apply b e) es) :
      TraceJustified scopes b (e :: es)

/-- **Corollaire par induction.** Une trace justifiée préserve exactement l'ensemble des
    solutions compatibles du plateau de départ : toute solution compatible avant la trace
    l'est encore après, et réciproquement. -/
theorem traceJustified_preserves {scopes : Scopes ι} {b : Board ι V} {es : List (Effect ι V)}
    (h : TraceJustified scopes b es) :
    Board.CompatibleSolutions scopes (applyAll b es) = Board.CompatibleSolutions scopes b := by
  induction h with
  | nil b => rw [applyAll_nil]
  | cons he _ ih => rw [applyAll_cons, ih, justified_preserves he]

/-- **Témoin de non-vacuité.** Sur une grille à une cellule et une valeur, placer l'unique
    valeur est justifié : la prémisse de `Justified` est satisfiable. -/
theorem witness_place_fin_one :
    Justified ({(Finset.univ : Finset (Fin 1))} : Scopes (Fin 1))
      (Board.empty : Board (Fin 1) (Fin 1)) (Effect.place 0 0) :=
  Justified.place (by simp [Board.empty, State.empty])
    (fun σ _ => Subsingleton.elim (σ 0) 0)

/-- **Témoin négatif.** Sur une grille à deux cellules et deux valeurs, placer `1` en la
    première cellule n'est **pas** justifié : la permutation `0 ↦ 1, 1 ↦ 0` est une autre
    solution compatible du plateau vide. La justification est donc une vraie condition, pas
    une hypothèse toujours vraie. -/
theorem witness_place_fin_two_not_justified :
    ¬ Justified ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (Board.empty : Board (Fin 2) (Fin 2)) (Effect.place 0 1) := by
  intro h
  have hcompat : Board.Compatible ({(Finset.univ : Finset (Fin 2))} : Scopes (Fin 2))
      (Board.empty : Board (Fin 2) (Fin 2)) (fun x => x) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      obtain rfl : s = Finset.univ := by simpa using hs
      -- Les deux appartenances à `univ` ne servent pas ici : pour l'identité, `heq` est
      -- déjà l'égalité `c = c'` attendue.
      intro c c' _ _ heq
      exact heq
    · intro c v hv
      simp [Board.empty, State.empty] at hv
    · intro c
      exact trivial
  cases h with
  | place hfree hf =>
      have h1 : (0 : Fin 2) = 1 := hf (fun x => x) hcompat
      exact absurd h1 (by decide)

end Sudoku
