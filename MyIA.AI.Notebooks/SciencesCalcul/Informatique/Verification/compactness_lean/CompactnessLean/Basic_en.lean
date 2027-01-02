import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold

namespace CompactnessLean_en

/-!
# Compactness stops at second order

Section 4 of fold 1 of #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). It formalizes the canonical example: the collection of sentences
"the set has at least `n` elements" for every `n`, completed by the
second-order property "the set is finite".

* Every **finite part** of this collection has a model: a large enough finite
  type (`Fin (S.sup id + 1)`).
* The **whole** collection has none: a finite type has a bounded cardinal,
  and the bound `card + 1` contradicts it.

This is exactly what first-order compactness does not see: finiteness is
not a first-order sentence. The module assumes no axiom beyond Lean's
classical ones (`propext`, `Classical.choice`, `Quot.sound`):
`#print axioms` verifies this in the VERIF-09 notebook.

"At least `n` elements" is expressed by the existence of an injection
`Fin n ↪ α`: that is the shape the first-order sentence "there exist `n`
distinct elements" would take.
-/

/-- `α` has at least `n` elements: an injection from `Fin n` into `α`. -/
def AtLeast (n : Nat) (α : Type*) : Prop :=
  Nonempty (Fin n ↪ α)

/-- Every finite part of the lower bounds has a finite model:
`Fin (S.sup id + 1)` works for every `S : Finset Nat`, empty included. -/
theorem finite_subset_satisfiable (S : Finset Nat) :
    ∀ n ∈ S, AtLeast n (Fin (S.sup id + 1)) := by
  intro n hn
  refine ⟨⟨Fin.castLE (le_trans (Finset.le_sup (f := id) hn) (Nat.le_succ _)), ?_⟩⟩
  intro i j hij
  -- `Fin.val (Fin.castLE h i)` is `i.val` by definition: definitional
  -- equality suffices for `Fin.ext`.
  have hv : i.val = j.val := by simpa [Fin.val_castLE] using congrArg Fin.val hij
  exact Fin.ext hv

/-- The whole collection of lower bounds has **no** finite model: the
cardinal of a finite type is bounded, and the bound `card + 1` contradicts
it. This is the second-order half of the example: added to the collection,
finiteness makes it unsatisfiable while every finite part stays
satisfiable. -/
theorem no_finite_model_of_all_bounds {α : Type*} [Fintype α]
    (h : ∀ n : Nat, AtLeast n α) : False := by
  obtain ⟨f⟩ := h (Fintype.card α + 1)
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  exact absurd hcard (Nat.not_succ_le_self _)

/-- Without finiteness, the whole collection **does** have a model: `Nat`
itself, which satisfies every lower bound. First-order compactness
contradicts nothing here: what is missing is a first-order sentence that
says "finite". -/
theorem infinite_model_of_all_bounds : ∀ n : Nat, AtLeast n Nat := by
  intro n
  exact ⟨⟨Fin.val, Fin.val_injective⟩⟩

end CompactnessLean_en
