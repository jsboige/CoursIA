import Mathlib
import Sudoku.Basic
import Sudoku.ExactCover

/-!
# Sudoku.Uniqueness — transfert d'unicité entre solutions et couvertures exactes

Tranche T8 de #29197 (volet 4 de l'EPIC #26242), sous-issue #30689. Dépendance
déclarée : T1, fusionnée en #30511 (`fromSelection_toSelection`), qui ferme la
bijection entre affectations et sélections.

## Le manque que ce module comble

L'inventaire de #29197 relève, en écart 4, qu'**aucun énoncé d'unicité** n'existe
dans le lake : ni transfert entre solutions et couvertures exactes, ni calcul sur
une grille. `Sudoku.ExactCover.sudoku_iff_exact_cover` établit l'équivalence
d'**existence** — une structure admet une solution si et seulement si elle admet
une couverture exacte. Ce module établit l'équivalence d'**unicité**, celle dont
dépend toute la lecture « la grille a une solution unique » du solveur Python
(`dlx_certificates.py`, unicité mesurée par l'oracle).

## Résultat

`unique_solution_iff_unique_exact_cover` : sous l'hypothèse « pleine maison »
(`∀ s ∈ scopes, s.card = card V`, celle de `sudoku_iff_exact_cover`, satisfaite
par le 9×9),

  `UniqueSolution scopes ↔ UniqueExactCover scopes`.

Les deux sens se lisent sur la bijection déjà prouvée, sans aucun calcul neuf :
`solution_imp_exact_cover` et `exact_cover_imp_solution` donnent l'existence ;
`fromSelection_toSelection` et `toSelection_fromSelection` donnent l'unicité —
deux couvertures exactes distinctes se relèvent en deux solutions distinctes, et
réciproquement.

## Ce que le module ne dit pas, et pourquoi

`UniqueSolution` porte sur **toutes** les solutions d'une structure de portées ;
il ne dit rien d'une grille partiellement remplie. Cette unicité **sous
contraintes** est l'énoncé de T2 (`State.HasUniqueSolution`, sur les solutions
compatibles avec un état) et son transfert vers les couvertures exactes
demanderait d'encoder les indices dans la sélection — travail de T6, hors de
cette tranche.

L'hypothèse « pleine maison » est celle de `sudoku_iff_exact_cover`, et le module
établit qu'elle **ne se retire pas**. Deux énoncés la bordent :

- `card_le_of_isExactCover` : dès qu'une couverture exacte existe, toute portée
  déclarée porte au moins `card V` cellules — chaque valeur y est portée, et deux
  valeurs ne partagent pas une cellule. D'où `not_exists_exactCover_of_card_lt` :
  une portée non pleine interdit toute couverture exacte.
- `uniqueSolution_not_imp_uniqueExactCover` : sans l'hypothèse, l'unicité de
  solution n'implique **pas** l'unicité de la couverture exacte. Témoin sur une
  cellule et une valeur, portée vide : la solution est unique, aucune couverture
  exacte n'existe. Le transfert suppose donc l'hypothèse à juste titre, et ne se
  lit pas sur la seule bijection d'existence.

## Étude — un checker d'arbre de réfutation pour l'unicité

Le second volet de T8 est une **étude**, rendue ici avec son verdict.

Un certificat d'arbre de réfutation attesterait l'unicité sans énumérer les
solutions : pour chaque cellule de décision, chaque valeur concurrente ouvre une
branche qui se ferme sur une contradiction. Le vérificateur est linéaire en la
taille de l'arbre ; le problème est ailleurs, et il est double.

1. **La taille.** Un arbre de réfutation non trivial porte au moins les nœuds de
   l'arbre de recherche de la grille : la réfutation est un relevé de recherche,
   pas un raccourci. Un certificat est donc au mieux aussi gros que ce qu'il
   remplace, et sa vérification ne gagne que le temps de la recherche, pas sa
   place.
2. **Le cercle.** Un vérificateur qui ferme une branche en interrogeant un oracle
   d'unicité suppose ce qu'il prétend établir. Fermer une branche **sans** oracle
   demande un système d'inférence dont on sache qu'il est complet pour la
   réfutation — c'est exactement la question de complétude de T7, assumée
   ouverte par l'inventaire. Un checker honnête dépend donc de T7.

**Verdict : abandon motivé pour cette tranche, avec la dépendance nommée.** Le
lemme de transfert ci-dessus livre l'énoncé d'unicité que le lake n'avait pas, et
il est réutilisable quel que soit le sort du checker ; construire celui-ci avant
T7 produirait soit un vérificateur circulaire, soit un encodage de la recherche
brute dont le certificat égale la solution. La question se repose après T7, sur
la complétude relative au système des quinze règles.

## Axiomes

Le module n'ajoute aucune construction non constructive : il ne cite ni
`fromSelection` ni `Classical.choose`. Les axiomes attendus sont ceux du trio
standard du noyau Lean 4 (`propext`, `Classical.choice`, `Quot.sound`), hérités
de `Mathlib` et de `Sudoku.ExactCover`.
-/

set_option linter.unusedSectionVars false

namespace Sudoku

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- La structure `scopes` admet **exactement une** solution au sens de
    `IsSolution` — l'énoncé `∃! σ`. C'est l'unicité d'une structure de portées,
    par opposition à l'unicité **sous contraintes** de `State.HasUniqueSolution`
    (solutions compatibles avec un état partiel, T2). -/
def UniqueSolution (scopes : Scopes ι) : Prop :=
  ∃! σ : Solution ι V, IsSolution scopes σ

/-- La structure `scopes` admet **exactement une** couverture exacte au sens de
    `ExactCover.IsExactCover` — l'énoncé `∃! sel`. -/
def UniqueExactCover (scopes : Scopes ι) : Prop :=
  ∃! sel : ExactCover.Sel ι V, ExactCover.IsExactCover sel scopes

/-- **Sens direct du transfert d'unicité.** Si la structure admet exactement une
    solution, elle admet exactement une couverture exacte : l'existence est
    `solution_imp_exact_cover`, et deux couvertures exactes distinctes se
    relèvent en deux solutions distinctes par `exact_cover_imp_solution`. -/
theorem unique_exact_cover_of_unique_solution (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V)
    (h : UniqueSolution (V := V) scopes) : UniqueExactCover (V := V) scopes := by
  obtain ⟨σ, hσ, huniq⟩ := h
  refine ⟨toSelection σ, solution_imp_exact_cover scopes σ hσ hfull, ?_⟩
  intro sel hsel
  obtain ⟨σ', hσ', hto⟩ := exact_cover_imp_solution scopes sel hsel
  rw [← hto, huniq σ' hσ']

/-- **Sens retour du transfert d'unicité.** Si la structure admet exactement une
    couverture exacte, elle admet exactement une solution : l'existence est
    `exact_cover_imp_solution`, et deux solutions distinctes produisent deux
    sélections distinctes (`toSelection`), qui sont des couvertures exactes par
    `solution_imp_exact_cover`. -/
theorem unique_solution_of_unique_exact_cover (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V)
    (h : UniqueExactCover (V := V) scopes) : UniqueSolution (V := V) scopes := by
  obtain ⟨sel, hsel, huniq⟩ := h
  obtain ⟨σ, hσ, hto⟩ := exact_cover_imp_solution scopes sel hsel
  refine ⟨σ, hσ, ?_⟩
  intro σ' hσ'
  have hcov : ExactCover.IsExactCover (toSelection σ') scopes :=
    solution_imp_exact_cover scopes σ' hσ' hfull
  have h1 : toSelection σ' = toSelection σ := by
    rw [huniq (toSelection σ') hcov, hto]
  funext c
  have hmem : (c, σ' c) ∈ toSelection σ' := (mem_toSelection_iff σ' c (σ' c)).mpr rfl
  rw [h1] at hmem
  exact ((mem_toSelection_iff σ c (σ' c)).mp hmem).symm

/-- **Le lemme de transfert d'unicité (T8 de #29197).** Sous l'hypothèse « pleine
    maison » — celle de `sudoku_iff_exact_cover` — l'unicité d'une solution et
    l'unicité d'une couverture exacte sont la même propriété. -/
theorem unique_solution_iff_unique_exact_cover (scopes : Scopes ι)
    (hfull : ∀ s ∈ scopes, s.card = Fintype.card V) :
    UniqueSolution (V := V) scopes ↔ UniqueExactCover (V := V) scopes :=
  ⟨unique_exact_cover_of_unique_solution scopes hfull,
   unique_solution_of_unique_exact_cover scopes hfull⟩

/-- **Borner la négation.** Deux solutions distinctes suffisent à réfuter
    l'unicité — l'outil des témoins négatifs, sans avoir à manipuler `∃!`. -/
theorem notUniqueSolution_of_two (scopes : Scopes ι) {σ σ' : Solution ι V}
    (hne : σ ≠ σ') (hσ : IsSolution scopes σ) (hσ' : IsSolution scopes σ') :
    ¬ UniqueSolution (V := V) scopes := by
  rintro ⟨τ, _, huniq⟩
  exact hne ((huniq σ hσ).trans (huniq σ' hσ').symm)

/-- **Témoin de non-vacuité.** Sur l'instance la plus petite — une cellule, une
    valeur — le transfert s'applique et rend une unicité de couverture exacte
    qui n'est pas postulée : elle est obtenue par le lemme, depuis l'unicité de
    la solution (elle-même triviale, `Fin 1` étant un subsingleton). -/
theorem uniqueExactCover_fin_one :
    UniqueExactCover (V := Fin 1) ({Finset.univ} : Finset (Finset (Fin 1))) := by
  refine unique_exact_cover_of_unique_solution _ ?_ ?_
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    simp
  · refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
    · intro s hs c c' _ _ _
      exact Subsingleton.elim c c'
    · intro σ _
      funext c
      exact Subsingleton.elim _ _

/-- **Témoin négatif.** Une structure à deux valeurs et une portée d'une seule
    cellule admet au moins deux solutions : l'unicité est réfutable, et
    `notUniqueSolution_of_two` suffit à le montrer. -/
theorem witness_not_unique_two_solutions :
    ¬ UniqueSolution (V := Fin 2)
      ({(({(0 : Fin 2)} : Finset (Fin 2)))} : Finset (Finset (Fin 2))) := by
  refine notUniqueSolution_of_two (V := Fin 2) _
    (σ := fun _ => (0 : Fin 2)) (σ' := fun _ => (1 : Fin 2)) ?_ ?_ ?_
  · intro h
    have h0 : (0 : Fin 2) = 1 := congrFun h 0
    exact absurd h0 (by decide)
  · intro s hs c c' hc hc' _
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [Finset.mem_singleton] at hc hc'
    rw [hc, hc']
  · intro s hs c c' hc hc' _
    rw [Finset.mem_singleton] at hs
    subst hs
    rw [Finset.mem_singleton] at hc hc'
    rw [hc, hc']

/-! ## L'hypothèse « pleine maison » ne se retire pas

Le transfert ci-dessus la suppose, comme `sudoku_iff_exact_cover`. Les deux
énoncés qui suivent montrent qu'elle n'est pas un confort d'écriture : elle est
**nécessaire à l'existence** d'une couverture exacte, et l'énoncé d'unicité seul
ne l'implique pas. -/

/-- **Nécessité de la pleine maison pour l'existence.** Si `sel` couvre exactement
    `scopes` et que `s ∈ scopes`, alors `card V ≤ s.card` : chaque valeur est portée
    par une cellule de `s` (seconde composante de `IsExactCover`), et deux valeurs
    distinctes ne peuvent partager la même cellule (unicité de la valeur d'une
    cellule, première composante). L'injection `V → s` ainsi construite force la
    minoration. -/
theorem card_le_of_isExactCover (scopes : Scopes ι) (sel : ExactCover.Sel ι V)
    (hec : ExactCover.IsExactCover sel scopes) {s : Finset ι} (hs : s ∈ scopes) :
    Fintype.card V ≤ s.card := by
  classical
  set g : V → ι := fun v => (hec.2 s hs v).choose with hg
  have hgs : ∀ v, g v ∈ s := fun v => ((hec.2 s hs v).choose_spec.1).1
  have hgm : ∀ v, (g v, v) ∈ sel := fun v => ((hec.2 s hs v).choose_spec.1).2
  have hinj : Function.Injective g := by
    intro v v' hvv
    have h1 : (g v', v) ∈ sel := by
      have := hgm v
      rwa [hvv] at this
    obtain ⟨w, _, huniq⟩ := hec.1 (g v')
    exact (huniq v h1).trans (huniq v' (hgm v')).symm
  have himg : (Finset.univ.image g).card = Fintype.card V := by
    rw [Finset.card_image_of_injective (Finset.univ : Finset V) hinj, Finset.card_univ]
  have hsub : Finset.univ.image g ⊆ s := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc
    exact hgs v
  calc Fintype.card V = (Finset.univ.image g).card := himg.symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- **Une portée non pleine interdit toute couverture exacte.** Corollaire direct :
    dès qu'une portée déclarée porte moins de cellules que de valeurs, il n'existe
    aucune couverture exacte — la pleine maison n'est donc pas une commodité de
    l'énoncé capstone, c'est une condition d'existence. -/
theorem not_exists_exactCover_of_card_lt (scopes : Scopes ι) {s : Finset ι}
    (hs : s ∈ scopes) (hlt : s.card < Fintype.card V) :
    ¬ ∃ sel : ExactCover.Sel ι V, ExactCover.IsExactCover sel scopes := by
  rintro ⟨sel, hec⟩
  exact absurd (card_le_of_isExactCover scopes sel hec hs) (not_le.mpr hlt)

/-- Sur une cellule et une valeur, la portée vide ne contraint rien : l'affectation
    est unique. -/
theorem uniqueSolution_empty_scope :
    UniqueSolution (V := Fin 1) ({∅} : Finset (Finset (Fin 1))) := by
  refine ⟨fun _ => (0 : Fin 1), ?_, ?_⟩
  · intro s _ c c' _ _ _
    exact Subsingleton.elim c c'
  · intro σ _
    funext c
    exact Subsingleton.elim _ _

/-- Sur la même instance, aucune sélection n'est une couverture exacte : la portée
    vide ne peut porter aucune valeur. -/
theorem not_exists_exactCover_empty_scope :
    ¬ ∃ sel : ExactCover.Sel (Fin 1) (Fin 1),
      ExactCover.IsExactCover sel ({∅} : Finset (Finset (Fin 1))) := by
  rintro ⟨sel, hec⟩
  obtain ⟨c, hc, -⟩ := hec.2 ∅ (Finset.mem_singleton_self ∅) (0 : Fin 1)
  exact absurd hc.1 (Finset.notMem_empty c)

/-- **Le transfert échoue sans l'hypothèse.** Témoin : sur une cellule et une
    valeur, avec la portée vide pour seule portée, l'unicité de la solution est
    acquise mais l'unicité de la couverture exacte est fausse (il n'y a aucune
    couverture exacte). L'implication « unicité de solution ⟹ unicité de
    couverture exacte » exige donc la pleine maison, et ne se lit pas sur la seule
    bijection d'existence. -/
theorem uniqueSolution_not_imp_uniqueExactCover :
    ¬ (UniqueSolution (V := Fin 1) ({∅} : Finset (Finset (Fin 1))) →
        UniqueExactCover (V := Fin 1) ({∅} : Finset (Finset (Fin 1)))) := by
  intro h
  obtain ⟨sel, hsel, -⟩ := h uniqueSolution_empty_scope
  exact not_exists_exactCover_empty_scope ⟨sel, hsel⟩

end Sudoku
