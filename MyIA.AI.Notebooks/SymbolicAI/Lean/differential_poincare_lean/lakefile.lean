/-
  Lac du temoin Poincare — qinz1yang/differential-geometry
  ========================================================

  Second lake d'enveloppe de l'EPIC #18205 (Pli 1, sub-grain 2 ; Pli 2 pour
  le temoin de chaine). Il porte le temoin `Poincare.lean` (et son miroir
  anglais `Poincare_en.lean`), son compagnon `PoincareChain.lean` (et son
  miroir `PoincareChain_en.lean`), et declare la meme dependance que
  `../differential_lean`, au meme tag de
  release v0.1.3 (commit 7a48598d35109aa99d1cc678e2724c213cdf4ff3).

  Pourquoi deux lacs : l'import `Topology.ThreeManifold.Poincare` clot a
  lui seul sur 14 197 modules de l'amont, alors que les trois imports de
  `DifferentialTour.lean` en demandent 443 (mesure du 30/11 sur #29362).
  `PoincareChain.lean` importe ce meme module : sa fermeture contient la
  sienne. Il vit donc ici, aux cotes de `Poincare.lean` dont il est le
  compagnon (Pli 2, deplace a l'octet identique le 2026-12-17), pour que
  `../differential_lean` garde sa fermeture reduite.
  Dans un seul lake, `lake build` construisait les 14 198 et la jambe CI ne
  finissait pas (9 departs pour 0 verdict). Ce lac reste DECLARE au manifeste
  CI. Sa jambe avait ete suspendue jusqu'au cache du rev epingle (#29362,
  option A sur l'issue fille #29465) : elle est RELEVEE. Les artefacts de
  l'amont sont publies hors du cache Actions (release
  `differential-poincare-7a48598d3510`, manifeste `coursia-lean-artifact/1`)
  et restaures par `scripts/lean/restore_differential_poincare_artifact.py`
  avant `lake build` (cle `pre-build-script` du manifeste CI).

  Aucune source de l'amont n'est recopiee, aucun fork n'est fait. Le temoin
  est deplace ici a l'octet identique, non reecrit.

  Le lake reste en Lean v4.33.1 alors que le parc CoursIA est en v4.33.0 :
  exception documentee, comme pour `differential_lean` — l'amont declare
  lui-meme `leanprover/lean4:v4.33.1` dans son lean-toolchain.

  Reference : https://github.com/qinz1yang/differential-geometry
  Licence   : Apache-2.0
  Issue     : #18205 (EPIC origami geometrie differentielle), #29362

  Dépendance Mathlib : INDIRECTE, transitive (déclaré, #33461, mesure du
  2026-12-21). Même amont que `../differential_lean` : le paquet
  `DifferentialGeometry` épinglé (tag v0.1.3) déclare `require mathlib`
  @ `v4.33.1` (leanprover-community) dans son `lakefile.toml`. Ce
  manifeste ne nomme pas Mathlib : la dépendance est transitive, portée
  par l'amont.
-/

import Lake
open Lake DSL

package «differential_poincare_lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require DifferentialGeometry from git
  "https://github.com/qinz1yang/differential-geometry" @ "v0.1.3"

@[default_target]
lean_lib «Poincare» where
  -- globs incluent le sibling EN (i18n #4980) pour que `lake build` l'elabore
  -- aussi : sans cela, Poincare_en.lean n'est jamais compile et un Lean CI
  -- vert est un faux pass (orphan-trap #6749). Meme pattern que
  -- differential_lean, social_choice_lean_peters et sudoku_lean.
  -- `PoincareChain` et `PoincareChain_en` (Pli 2) suivent la meme regle.
  globs := #[`Poincare, `Poincare_en, `PoincareChain, `PoincareChain_en]
