# `differential_poincare_lean` — témoin de la conjecture de Poincaré

Lac d'enveloppe de l'EPIC **#18205** (« origami » : géométrie différentielle en Lean). Il porte
le témoin de la conjecture de Poincaré (Pli 1, sub-grain 2), son compagnon de chaîne
`PoincareChain` (Pli 2), et déclare la même dépendance Lake que son voisin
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

## Le compagnon de chaîne (Pli 2)

`PoincareChain.lean` (et son jumeau anglais `PoincareChain_en.lean`, même convention) descend
la chaîne que la preuve de l'énoncé emprunte : il importe le module qui énonce la conjecture
plus deux autres maillons de l'amont (`Moise352Producer`, `PoincareEndgame`) et interroge par
`#print axioms` la dépendance axiomatique de chaque maillon — Moïse, Hamilton, l'extinction
contrôlée, la conjecture lisse, puis l'énoncé topologique. Ce fichier ne prouve pas la
conjecture : il vérifie que la chaîne publiée ne triche pas. Sa clôture d'imports contient
celle du témoin : il vit dans ce lac, à côté de `Poincare.lean` dont il est le compagnon, où
il a été déplacé à l'octet identique le 2026-12-17 pour que `differential_lean` garde sa
fermeture réduite (décision du 08/12 sur #29362). Conception et lectures :
[note de conception du Pli 2](../../../../docs/lean/origami-pli2-note-conception.md).

## Pourquoi un lac à part

La clôture d'imports du témoin couvre **presque tout l'amont** ; les trois imports de
`DifferentialTour.lean` n'en occupent qu'**une fraction**, presque tout entière incluse dans
cette clôture (mesure du 30/11 sur #29362 : parcours des lignes `import` du rev épinglé).
Dans un seul lake, un `lake build` par défaut construisait la clôture entière et la jambe CI
était coupée à son plafond sans verdict. Séparé, la jambe de `differential_lean` ne construit
plus que la fraction du premier témoin ; sa durée dans la CI reste à mesurer. Ce lac-ci porte
la part lourde — et le compagnon `PoincareChain`, qui importe ce même module, fait partie de
cette part lourde : c'est pourquoi il vit ici.

## Place dans la CI

Le lac est **déclaré au manifeste** de la matrice Lean CI (`scripts/lean/ci_lakes.json`,
entrée `differential_poincare`). Sa jambe a été **suspendue** le temps de produire le cache
du rev épinglé (`ci-leg: suspended-until-cached`, tracker #29465) : elle est **relevée**.

Les modules compilés de l'amont sont désormais **publiés hors du cache Actions** — release
GitHub `differential-poincare-7a48598d3510`, manifeste `coursia-lean-artifact/1` — et
**restaurés avant `lake build`** par `scripts/lean/restore_differential_poincare_artifact.py`
(cle `pre-build-script` du manifeste, comme `nf_bb_lean`). Le restaurateur :

- vérifie l'empreinte du manifeste, épinglée dans le script lui-même ;
- refuse toute révision différente de `7a48598d35109aa99d1cc678e2724c213cdf4ff3` ;
- materialise le paquet amont à la révision épinglée avant d'y poser les artefacts ;
- contrôle la taille et le SHA-256 de **chaque** fichier restauré.

Concrètement, dans la matrice :

- une PR qui touche ce lac — ou le restaurateur — déclenche sa construction ;
- `lake build` n'a plus à compiler l'amont : il ne construit que les quatre témoins du lac.

La suspension reste un mécanisme du dispatcher, fail-CLOSED (une suspension sans tracker
est refusée ; jamais de `continue-on-error`). Construire le lac = la recette ci-dessous.

## Construire

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Lean/differential_poincare_lean
lake update                 # récupère l'amont épinglé et la Mathlib de sa toolchain
lake exe cache get          # oleans Mathlib précompilés
lake build                  # élabore Poincare, Poincare_en, PoincareChain, PoincareChain_en
lake env lean Poincare.lean # lit le `#print axioms`
```

À froid, le build des quatre témoins a été journalisé à **plusieurs heures** sur `myia-po-2025`
le 2026-10-21, hors CI, avec `LEAN_NUM_THREADS = 4` (table **Mesures relevées** du README de
`differential_lean`). L'amont ne publie aucun artefact réutilisable par notre épingle : ses
sources sont compilées ici. En CI, cette compilation de l'amont est court-circuitée par les
artefacts publiés (voir « Place dans la CI »), produits par
`scripts/lean/publish_differential_poincare_artifact.py`.

## Voir aussi

- [#18205](https://github.com/jsboige/CoursIA/issues/18205) — EPIC origami géométrie différentielle
- [#23499](https://github.com/jsboige/CoursIA/issues/23499) — Pli 2 : le compagnon de chaîne et le carnet Lean-42
- [#29362](https://github.com/jsboige/CoursIA/issues/29362) — jambe CI de l'enveloppe ; [#29465](https://github.com/jsboige/CoursIA/issues/29465) — option A (cache du rev épinglé)
- [`differential_lean/`](../differential_lean/) — premier témoin (lemme de Morse, cohomologie de de Rham, Bonnet–Myers)
