import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# La compacité s'arrête au second ordre

Section 4 du pli 1 de #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). On y formalise l'exemple canonique : la collection des phrases
« l'ensemble a au moins `n` éléments » pour chaque `n`, complétée par la
propriété second-ordre « l'ensemble est fini ».

* Chaque **partie finie** de cette collection a un modèle : un type fini
  assez grand (`Fin (S.sup id + 1)`).
* La collection **entière** n'en a pas : un type fini a un cardinal borné,
  donc la borne `card + 1` la contredit.

C'est exactement ce que la compacité du premier ordre ne voit pas : la
finitude n'est pas une phrase du premier ordre. Le module ne suppose aucun
axiome au-delà des classiques de Lean (`propext`, `Classical.choice`,
`Quot.sound`) : `#print axioms` le vérifie dans le carnet VERIF-09.

On exprime « au moins `n` éléments » par l'existence d'une injection
`Fin n ↪ α` : c'est la forme que prendrait la phrase du premier ordre
« il existe `n` éléments distincts ».
-/

/-- `α` a au moins `n` éléments : une injection de `Fin n` dans `α`. -/
def AtLeast (n : Nat) (α : Type*) : Prop :=
  Nonempty (Fin n ↪ α)

/-- Chaque partie finie des bornes inférieures a un modèle fini :
`Fin (S.sup id + 1)` convient pour tout `S : Finset Nat`, vide compris. -/
theorem finite_subset_satisfiable (S : Finset Nat) :
    ∀ n ∈ S, AtLeast n (Fin (S.sup id + 1)) := by
  intro n hn
  refine ⟨⟨Fin.castLE (le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _)), ?_⟩⟩
  intro i j hij
  -- `Fin.val (Fin.castLE h i)` est `i.val` par définition : la défeq
  -- suffit à `Fin.ext`.
  have hv : i.val = j.val := by simpa [Fin.val_castLE] using congrArg Fin.val hij
  exact Fin.ext hv

/-- La collection entière des bornes inférieures n'a **pas** de modèle
fini : le cardinal d'un type fini est borné, et la borne `card + 1` le
contredit. C'est la moitié second-ordre de l'exemple : ajoutée à la
collection, la finitude la rend insatisfiable alors que chaque partie
finie reste satisfiable. -/
theorem no_finite_model_of_all_bounds {α : Type*} [Fintype α]
    (h : ∀ n : Nat, AtLeast n α) : False := by
  obtain ⟨f⟩ := h (Fintype.card α + 1)
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  exact absurd hcard (Nat.not_succ_le_self _)

/-- Sans la finitude, la collection entière **a** un modèle : `Nat` lui-même,
qui vérifie toutes les bornes inférieures. La compacité du premier ordre
ne contredit donc rien ici : ce qui manque, c'est une phrase du premier
ordre qui dirait « fini ». -/
theorem infinite_model_of_all_bounds : ∀ n : Nat, AtLeast n Nat := by
  intro n
  exact ⟨⟨Fin.val, Fin.val_injective⟩⟩
