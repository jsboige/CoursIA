import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic.Linarith

/-!
# Section 3 — l'infiniment petit n'existe pas dans les réels

Section 3 du pli 1 de #35214 (Sheydvasser, *Calculus and Second-Order Logic*,
19/12/2026). On y formalise ce que la lecture du premier ordre d'un nombre
réel laisse de côté : dans les réels standard, il n'y a **aucun**
infinitésimal positif.

L'argument de l'article se décompose en deux moitiés, toutes deux formalisées
dans ce module :

* **moitié 1 (réels standard)** — les réels sont *archimédiens* : pour tout
  réel positif `x`, il existe un entier `n > 0` tel que `1/n < x`. Aucun réel
  positif n'est donc plus petit que tous les rationnels positifs.
* **moitié 2 (réels non standard)** — Mathlib porte les hyperréels `ℝ*`
  (`Mathlib/Analysis/Real/Hyperreal.lean`, épinglé `db584cd6`) : `ε` y est un
  infinitésimal strictement positif, plus petit que tout réel standard
  positif. De plus, l'image des réels standard dans `ℝ*` est majorée mais n'a
  pas de plus petit majorant : si `B` la majore, `B - 1` la majore encore.

Le module formalise donc les deux moitiés. Les deux autres résultats
ci-dessous sont des faits d'ordre élémentaires sur `ℝ`, pas des témoins de
l'échec de complétude dans un modèle non standard. Cette distinction compte :
l'ensemble `{x : ℝ | x < 1}` a bien `1` pour majorant minimal, y compris dans
un modèle non standard — l'ensemble sans plus petit majorant est l'image des
réels standard dans `ℝ*`.

Le module ne suppose aucun axiome au-delà des classiques de Lean
(`propext`, `Classical.choice`, `Quot.sound`) : `#print axioms` le vérifie
dans le carnet VERIF-09.
-/

/-- Les réels sont archimédiens : pour tout `x > 0`, il existe un entier
`n > 0` tel que `1 / n < x`. Il n'existe donc pas d'infinitésimal positif
dans `ℝ`. -/
theorem pas_d_infinitesimal_positif (x : ℝ) (hx : 0 < x) :
    ∃ n : ℕ, 0 < (n : ℝ) ∧ 1 / (n : ℝ) < x := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine ⟨n + 1, by positivity, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hn

/-- `1` est le **majorant minimal** des éléments strictement inférieurs à `1` :
il les majore tous, et tout majorant `M` de ces éléments satisfait `1 ≤ M`.
C'est un fait d'ordre élémentaire sur `ℝ`, vrai aussi dans un modèle non
standard : l'ensemble sans plus petit majorant est l'image des réels
standard, pas `{x | x < 1}`. -/
theorem majorant_minimal_des_inferieurs :
    IsLUB {x : ℝ | x < 1} 1 := by
  constructor
  · intro x hx
    exact le_of_lt hx
  · intro M hM
    by_cases h : M < 1
    · -- `M` est lui-même inférieur à `1`, donc majoré par `M` ; mais le
      -- milieu de `M` et `1` est inférieur à `1` et strictement supérieur à
      -- `M` : contradiction.
      have hx : (M + 1) / 2 < 1 := by linarith
      have hle : (M + 1) / 2 ≤ M := hM hx
      linarith
    · exact le_of_not_gt h

/-- Les éléments strictement inférieurs à `1` n'ont **aucun plus grand
élément** : pour tout `x < 1`, il existe un élément strictement plus grand
encore inférieur à `1`. Avec `majorant_minimal_des_inferieurs`, cela dit que
l'ensemble `{x | x < 1}` a un majorant minimal et aucun plus grand élément —
le tableau des réels standard. -/
theorem pas_de_plus_grand_inferieur (x : ℝ) (hx : x < 1) :
    ∃ y : ℝ, x < y ∧ y < 1 :=
  ⟨(x + 1) / 2, by linarith, by linarith⟩

/-- Dans les hyperréels de Mathlib, `ε` est un infinitésimal strictement
positif, plus petit que tout réel standard strictement positif. -/
theorem infinitesimal_positif_hyperreel :
    0 < Hyperreal.epsilon ∧ ∀ r : ℝ, 0 < r → Hyperreal.epsilon < (r : ℝ*) :=
  ⟨Hyperreal.epsilon_pos, fun r hr => Hyperreal.epsilon_lt_of_pos hr⟩

/-- L'image des réels standard dans `ℝ*` n'a pas de plus petit majorant :
si `B` majore tous les réels standard vus dans `ℝ*`, alors `B - 1` les
majore aussi et est strictement plus petit que `B`. -/
theorem image_reels_standard_sans_majorant_minimal (B : ℝ*)
    (hB : ∀ r : ℝ, (r : ℝ*) ≤ B) :
    ∃ B' : ℝ*, B' < B ∧ ∀ r : ℝ, (r : ℝ*) ≤ B' := by
  refine ⟨B - 1, by linarith, fun r => ?_⟩
  have h := hB (r + 1)
  push_cast at h
  linarith
