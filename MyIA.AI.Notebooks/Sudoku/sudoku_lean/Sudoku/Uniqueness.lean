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

L'hypothèse « pleine maison » est celle de `sudoku_iff_exact_cover`. Sa nécessité
pour le seul transfert d'unicité n'est **pas** tranchée ici : la lever (ou
montrer qu'une portée non pleine interdit toute couverture exacte, donc que les
deux côtés échouent ensemble) est un énoncé distinct, non prouvé dans ce module.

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

end Sudoku
