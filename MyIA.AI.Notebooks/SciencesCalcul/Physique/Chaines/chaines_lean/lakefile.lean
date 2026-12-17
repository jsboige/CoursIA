import Lake
open Lake DSL

/-! # Lake Lean de la série Chaines — énumération du fil Chain Theory

Portage pédagogique du fichier amont `ChainAlpha.lean` de A. D. Wissner-Gross
(dépôt physical-superintelligence/chain-theory, révision a28db899). Le dépôt
déclare Apache-2.0 et CC-BY-4.0 ; la licence qui couvre ce fichier n'est pas
établie par l'archive, donc les deux sont nommées et l'attribution est
conservée. Le fichier est conservé au gisement bibliographique. Le noyau Lean
recalcule les 169 produits et les 172 enregistrements à partir des
définitions : aucun nombre n'est lu dans une sortie de carnet.

**Pas de dépendance Mathlib** : entiers, listes et `decide +kernel`
suffisent, donc le lac se construit en secondes. `globs` (et non les racines
par défaut) pour que `lake build` découvre le jumeau `*_en` (#4980). -/

package «chaines» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «Chaines» where
  -- `Chaines.Enumeration` : énumération commentée en français ; son jumeau
  -- `Chaines.Enumeration_en` ne diffère que par les docstrings, le namespace
  -- `Chaines_en` et l'en-tête (#4980, patron A).
  globs := #[.submodules `Chaines]
