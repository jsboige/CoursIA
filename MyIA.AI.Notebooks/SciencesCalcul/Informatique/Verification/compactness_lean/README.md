# Compacité — les sections 3 et 4 de VERIF-09

Module Lean du carnet **VERIF-09 — La compacité du premier ordre** (ex Lean-49 ; pli 1 de
l'Epic Origami #35214). Il formalise l'exemple canonique de Sheydvasser,
*Calculus and Second-Order Logic* (19/12/2026) : la collection des phrases
« l'ensemble a au moins `n` éléments » pour chaque `n`, complétée par la
propriété second-ordre « l'ensemble est fini ».

## Statut

- **Toolchain** : v4.33.0 ; Mathlib épinglée au rev `db584cd6d46c92f209a44c0f1c829460d327499d` (même pin que `mathlib_examples`).
- **Compte de sorry** : 0. Axiomes des théorèmes : `propext`, `Classical.choice`, `Quot.sound` (aucun pour `infinite_model_of_all_bounds`) — vérifié par `#print axioms` dans le carnet.
- **Build** : `lake exe cache get && lake build` — SUCCESS.
- **Couverture i18n (EPIC #4980)** : `Basic.lean` et `Section3.lean` FR canoniques + siblings `Basic_en.lean` / `Section3_en.lean` (namespace `CompactnessLean_en`), conformes à `check_i18n_siblings.py`.

## Modules

| Fichier | `_en` | sorry | Description |
|---------|-------|-------|-------------|
| `CompactnessLean/Basic.lean` | `CompactnessLean/Basic_en.lean` | 0 | Chaque partie finie des bornes inférieures a un modèle fini ; le tout n'en a pas ; `ℕ` en est un sans la finitude |
| `CompactnessLean/Section3.lean` | `CompactnessLean/Section3_en.lean` | 0 | Réels archimédiens (`pas_d_infinitesimal_positif`), `1` majorant minimal de `{x \| x < 1}` (`majorant_minimal_des_inferieurs`), aucun plus grand élément (`pas_de_plus_grand_inferieur`) ; hyperréels Mathlib : `ε` infinitésimal positif (`infinitesimal_positif_hyperreel`) et image des réels standard sans plus petit majorant (`image_reels_standard_sans_majorant_minimal`) |
| `CompactnessLean/MathlibSmoke.lean` | — | 0 | Témoin d'existence : `#check @FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable` (`Mathlib/ModelTheory/Satisfiability.lean:100`) |

## Portée honnête

Ce module formalise les sections 3 et 4. La section 2 (théorie des réels
𝒜_ℝ comme structure de Mathlib) est illustrée dans le carnet, pas prouvée
ici : la formalisation de 𝒜_ℝ est un chantier distinct, consigné dans la
réserve de l'Epic #35214.
