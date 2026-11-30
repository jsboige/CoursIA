# `differential_poincare_lean` — témoin de la conjecture de Poincaré

Lac d'enveloppe de l'EPIC **#18205** (« origami » : géométrie différentielle en Lean), Pli 1,
sub-grain 2. Il porte un seul témoin et déclare la même dépendance Lake que son voisin
[`differential_lean/`](../differential_lean/), au même tag de release.

| | |
|---|---|
| Dépôt amont | [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry) |
| Tag épinglé | **`v0.1.3`** — commit `7a48598d35109aa99d1cc678e2724c213cdf4ff3` |
| Licence amont | **Apache-2.0** |
| `lean-toolchain` amont | `leanprover/lean4:v4.33.1` (exception documentée, comme `differential_lean`) |
| Module importé | `DifferentialGeometry.Topology.ThreeManifold.Poincare` |
| Énoncé amont | `Topology/ThreeManifold/Poincare.lean:12` |
| Théorème | `DifferentialGeometry.Topology.poincare_conjecture` |

## Ce que le témoin mesure

`Poincare.lean` (et son jumeau anglais `Poincare_en.lean`, convention i18n #4980) importe le
module amont qui **énonce** la conjecture de Poincaré et demande au noyau Lean, par
`#print axioms`, la liste des axiomes dont cet énoncé dépend. L'énoncé porte sur une variété
`M` de dimension 3, séparée, compacte et simplement connexe, et conclut
`Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)`.

Le fichier ne **déclare** aucun axiome et ne **prouve** rien : il interroge une dépendance.
Un énoncé qui dépendrait d'un axiome prohibé (`sorryAx`, `native_decide.*`) y est visible en
clair, sans qu'aucune preuve n'ait été réécrite.

## Pourquoi un lac à part

La clôture d'imports du témoin compte **14 197** modules de l'amont ; les trois imports de
`DifferentialTour.lean` en comptent **443**, dont 442 déjà dans cette clôture (mesure du
30/11 sur #29362 : parcours des lignes `import` du rev épinglé). Dans un seul lake, un
`lake build` par défaut construisait les 14 198 et la jambe CI était coupée à son plafond
sans verdict. Séparé, la jambe de `differential_lean` ne construit plus que ces 443 modules ;
sa durée dans la CI reste à mesurer. Ce lac-ci porte la part lourde.

## Place dans la CI

Le lac est **déclaré au manifeste** de la matrice Lean CI (`scripts/lean/ci_lakes.json`,
entrée `differential_poincare`), avec sa jambe **suspendue jusqu'au cache du rev épinglé**
(`ci-leg: suspended-until-cached`, tracker #29465). Concrètement, tant que l'option A de
#29362 n'est pas livrée :

- une PR qui ne touche pas ce lac ne déclenche pas sa construction ;
- une PR qui touche `differential_poincare_lean/**` ou son `lakefile.lean` garde sa jambe,
  qui construit depuis les sources et dépasse le plafond de la matrice.

## Construire

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Lean/differential_poincare_lean
lake update                 # récupère l'amont épinglé et Mathlib v4.33.1
lake exe cache get          # oleans Mathlib précompilés
lake build                  # élabore Poincare et Poincare_en
lake env lean Poincare.lean # lit le `#print axioms`
```

À froid, le build des quatre témoins a été journalisé à **11 253 s** sur `myia-po-2025`
le 2026-10-21, hors CI, avec `LEAN_NUM_THREADS = 4` (table **Mesures relevées** du README de
`differential_lean`). L'amont ne publie aucun artefact réutilisable par notre épingle : ses
sources sont compilées ici.

## Voir aussi

- [#18205](https://github.com/jsboige/CoursIA/issues/18205) — EPIC origami géométrie différentielle
- [#29362](https://github.com/jsboige/CoursIA/issues/29362) — jambe CI de l'enveloppe ; [#29465](https://github.com/jsboige/CoursIA/issues/29465) — option A (cache du rev épinglé)
- [`differential_lean/`](../differential_lean/) — premier témoin (lemme de Morse, cohomologie de de Rham, Bonnet–Myers)
