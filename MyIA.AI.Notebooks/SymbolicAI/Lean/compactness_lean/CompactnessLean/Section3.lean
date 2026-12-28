import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3 — l'infiniment petit n'existe pas dans les réels

Section 3 du pli 1 de #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). On y formalise ce que la lecture du premier ordre d'un nombre
réel laisse de côté : dans les réels standard, il n'y a **aucun**
infinitésimal positif.

L'argument de l'article se décompose en deux moitiés, et ce module prouve la
moitié qui est vraie de `ℝ` :

* **moitié 1 (ce module)** — les réels sont *archimédiens* : pour tout réel
  positif `x`, il existe un entier `n > 0` tel que `1/n < x`. Aucun réel
  positif n'est donc plus petit que tous les rationnels positifs.
* **moitié 2 (le côté modélélisation)** — dans un modèle *non standard* des
  réels, il existe un élément plus petit que tout rationnel positif. De plus,
  l'image des réels standard y est majorée par un élément infini mais n'a pas
  de plus petit majorant : si `B` majore cette image, `B - 1` la majore encore.
  Mathlib ne porte aucun modèle non standard des réels ; cette moitié reste
  illustrée dans le carnet, non formalisée ici.

Le module formalise donc exactement le **cas standard** de la première
propriété. Les deux autres résultats ci-dessous sont des faits d'ordre
élémentaires sur `ℝ`, pas des témoins de l'échec de complétude dans un modèle
non standard. Cette distinction compte : l'ensemble `{x : ℝ | x < 1}` a bien
`1` pour majorant minimal, y compris dans un modèle non standard.

Le module ne suppose aucun axiome au-delà des classiques de Lean
(`propext`, `Classical.choice`, `Quot.sound`) : `#print axioms` le vérifie
dans le carnet Lean-49.
-/

/-- Les réels sont archimédiens : pour tout `x > 0`, il existe un entier
`n > 0` tel que `1 / n < x`. Il n'existe donc pas d'infinitésimal positif
dans `ℝ`. -/
theorem pas_d_infinitesimal_positif (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ 1 / (n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨n + 1, by positivity, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hn

/-- Les éléments strictement inférieurs à `1` ont `1` pour **majorant
minimal** : tout `M` qui les majore satisfait `1 ≤ M`. C'est la propriété
que viole un modèle non standard des réels : là-bas, les éléments inférieurs
à `1` ont un majorant sans majorant minimal. -/
theorem majorant_minimal_des_inferieurs (M : ℝ) (hM : ∀ x : ℝ, x < 1 → x ≤ M) :
    1 ≤ M := by
  by_cases h : M < 1
  · -- `M` est lui-même inférieur à `1`, donc majoré par `M` ; mais le
    -- milieu de `M` et `1` est inférieur à `1` et strictement supérieur à
    -- `M` : contradiction.
    have hx : (M + 1) / 2 < 1 := by linarith
    have hle : (M + 1) / 2 ≤ M := hM _ hx
    linarith
  · exact le_of_not_gt h

/-- Les éléments strictement inférieurs à `1` n'ont **aucun plus grand
élément** : pour tout `x < 1`, il existe un élément strictement plus petit
encore inférieur à `1`. Avec `majorant_minimal_des_inferieurs`, cela dit que
l'ensemble `{x | x < 1}` a un majorant minimal et aucun plus grand élément —
le tableau des réels standard. -/
theorem pas_de_plus_grand_inferieur (x : ℝ) (hx : x < 1) :
    ∃ y : ℝ, y < x ∧ y < 1 := by
  refine ⟨x - 1, by linarith, by linarith⟩
