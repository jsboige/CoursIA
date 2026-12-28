# Compacité — la section 4 de Lean-49

Module Lean du carnet **Lean-49 — La compacité du premier ordre** (pli 1 de
l'Epic Origami #35214). Il formalise l'exemple canonique de Sheydvasser,
*Calculus and Second-Order Logic* (19/12/2026) : la collection des phrases
« l'ensemble a au moins `n` éléments » pour chaque `n`, complétée par la
propriété second-ordre « l'ensemble est fini ».

## Statut

- **Toolchain** : v4.33.0 ; Mathlib épinglée au rev `db584cd6d46c92f209a44c0f1c829460d327499d` (même pin que `mathlib_examples`).
- **Compte de sorry** : 0. Axiomes des trois théorèmes : `propext`, `Classical.choice`, `Quot.sound` (aucun pour `infinite_model_of_all_bounds`) — vérifié par `#print axioms` dans le carnet.
- **Build** : `lake exe cache get && lake build` — SUCCESS.
- **Couverture i18n (EPIC #4980)** : `Basic.lean` FR canonique + sibling `Basic_en.lean` (namespace `CompactnessLean_en`), signatures et preuves byte-identiques.

## Modules

| Fichier | `_en` | sorry | Description |
|---------|-------|-------|-------------|
| `CompactnessLean/Basic.lean` | `CompactnessLean/Basic_en.lean` | 0 | Chaque partie finie des bornes inférieures a un modèle fini ; le tout n'en a pas ; `ℕ` en est un sans la finitude |
| `CompactnessLean/MathlibSmoke.lean` | — | 0 | Témoin d'existence : `#check @FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable` (`Mathlib/ModelTheory/Satisfiability.lean:100`) |

## Portée honnête

Ce module ne formalise que la section 4. Les sections 2 (théorie des réels
𝒜_ℝ comme structure de Mathlib) et 3 (propriété de la borne supérieure dans
les hyperréels) sont illustrées dans le carnet, pas prouvées ici : la
formalisation de 𝒜_ℝ est un chantier distinct, consigné dans la réserve de
l'Epic #35214.
