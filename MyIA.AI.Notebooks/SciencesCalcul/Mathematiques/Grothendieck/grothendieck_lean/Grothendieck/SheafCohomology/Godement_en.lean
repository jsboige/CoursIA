/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Grothendieck.SheafCohomology.Godement

/-!
# Part 95, brick 1: Godement cohomology — definition and calibrations

The P95 route stopped by Part 94 (see README, rank 94): the direct sheaf
corollary remains behind abelian sheafification (absent from Mathlib at the
lake's pin); the **flabby resolution** is the retained route — and it starts
by *naming* what the resolution computes. This module poses the **Godement
cohomology** of `F` on `U`: the homology of the complex of sections on `U`
of the canonical complex ([God58, Chap. II §5.1] — the historical
definition, prior to any Ext presentation).

## Content

1. `sectionsFunctorAdditive`: the "sections on `U`" functor
   `F ↦ F.obj (op U)`, with its `Additive` instance (single field
   `map_add`, by `rfl` — addition of natural transformations is
   componentwise; `PreservesZeroMorphisms` follows through Mathlib's
   `preservesZeroMorphisms_of_additive` bridge). Written by hand rather
   than through a generic evaluator — no dependency on an uncertain
   Mathlib instance name at the pin.
2. `godementSectionsComplex`: the complex of sections — the image of the
   canonical complex (Part 92) under the sections functor, via
   `Functor.mapHomologicalComplex`. Each stage is the group of sections
   `CⁿF(U)`, each differential the fieldwise action of `dⁿ`.
3. `godementCohomologyObj`: **Godement cohomology** `Hⁿ_God(U, F)` — the
   homology of that complex in degree `n`.
4. `godementSectionsComplex_X`: the definitional calibration of the stage —
   `(Γ(U, C^●F)).X n = godementCanonicalObj F n (op U)` by `rfl`, a bridge
   to the notations of Parts 89-92.
5. `godementSectionsComplex_d_zero`: the calibration of the degree-0
   differential — `(Γ(U, C^●F)).d 0 1 = d⁰(U)`, the component at `U` of the
   canonical step.
6. `exact_app_toGodement_godementCanonicalDZero`: **Part 91's step-B
   exactness, evaluated at `U`** — the sequence of sections
   `F(U) → C⁰F(U) → C¹F(U)` is exact. Evaluation at an open set is an exact
   functor (limits and colimits of presheaves are pointwise:
   `evaluationPreservesLimits`, `evaluation_preservesColimits`), so
   exactness transports along `Functor.exact_tfae` — no recourse to stalks
   or AB5.
7. `godementZerothCohomologyIso`: **brick 2 — `H⁰_God(U, F) ≅ F(U)` for
   `F` a sheaf** ([God58] II §5.1). Assembly without sheafification:
   `H⁰ = ker d⁰` (nothing in degree −1), then `ker d⁰(U) ≅ F(U)` because
   the kernel lift `F(U) ⟶ ker d⁰(U)` is epi (evaluated exactness,
   `Exact.epi_kernelLift`) and mono (the Godement unit is mono, Part 90,
   evaluated at `U`) — hence an iso (`isIso_iff_epi_and_mono`,
   `AddCommGrpCat` is balanced).
8. `godementCanonicalShortComplex` and `godementSectionsShortComplex` assemble
   the canonical complexes and their sections into short complexes. Their
   short exactness follows degreewise from Part 108 and pointwise evaluation.
9. `godementCohomologyMap`, `godementCohomologyConnecting`, and the three
   `godementCohomology_exact_*` theorems give the connecting map and the
   exactness of the resulting long sequence under the stated hypotheses.

## What this brick poses vs. what it leaves open

**Posed**: the full definition `Hⁿ_God(U, F) = Hⁿ(Γ(U, C^●F))`, the stage
and `d⁰` calibrations, the additive sections functor (a reusable brick — the
"flabby ⇒ Γ-acyclic" capstone (Part 102, merged #21072) will connect to it
after the stack is retargeted onto main), and **brick 2**:
`H⁰_God(U, F) ≅ F(U)` for `F` a sheaf — the sheafification wall identified
in the P95 plan is not needed here: the monomorphism of the unit (Part 90)
and step-B exactness (Part 91), both evaluated at `U`, suffice.
The long exact sequence below applies to a short exact sequence of
**presheaves** whose right-hand term has a monic Godement unit.

**Frontiers**: maps of canonical complexes were constructed in Parts 96–97.
The conditional long exact sequence does not establish exactness of sections
for arbitrary short exact sequences of sheaves, nor comparison with the usual
derived cohomology of sheaves.

## Stacks correspondence (group #12 of #28537, surveyed 2026-11-26)

The seven statements of the FR twin were compared one by one with the
reference `AxiomMath/Stacks`, file
`StacksFrontier/Topology/Sheaves/Cohomology/CechDerivedEffaceability/`
(`GodementResolution.lean`); the full table sits in the FR twin, section
« Correspondance Stacks ». The summary: **the two objects share a name but
not a content** — Stacks' *Godement presheaf* is `god R M (V) = ∏_{W ≤ V} M(W)`,
a product of **sections** over the sub-opens (`:152`, sections `GodSections`
`:99`), while the lake's canonical complex has stage 0 equal to the product of
the **stalks** `∏_{x ∈ U} Fₓ` (`Grothendieck/Godement.lean:58`). So
`sectionsFunctorAdditive` and `godementSectionsComplex` are **divergent**,
`godementCohomologyObj` and the two calibration theorems are **absent** at
Stacks (which defines no Godement cohomology group, and proves exactness of
the Čech complex of `god` by a contracting homotopy instead, `homotopyMap`
`:461`, `homotopyMap_id` `:558`), and `godementZerothCohomologyIso` is
**partial**: Stacks has the same mechanism — the embedding `godUnit` `:185`,
whose component at `V` is the identity, and the monomorphism `mono_godUnit`
`:204` — but obtains only a mono, where this lake obtains an iso. What Stacks
establishes and this module does not: the vanishing of the higher Čech
cohomology of `god` (`isZero_cechCohomology_god` `:598`), the route by which
Stacks reaches the effaceability of 01EN.

### Per-statement correspondence

Each statement of the FR twin carries the reference **in its own
docstring**; this module redeclares none of them (OK-CONSUMER), so the
English counterpart is the per-statement list below. The anchors are
measured on `AxiomMath/Stacks` commit `0fda22615cc6`.

- `sectionsFunctorAdditive` — **divergent**: `CechDerivedEffaceability/GodementResolution.lean:99` (`GodSections`), `:152` (`god`), `:166` (`god_obj`). Same word, two objects: in Stacks these are the sections of the **Godement presheaf** (the family of sections of `M` over the `W ≤ V`); here it is the **evaluation** `F ↦ F(U)` of a presheaf of abelian groups on an open. This is the most important point of the group: the divergence is written in both directions.
- `instance_Additive` — **divergent**: `CechDerivedEffaceability/GodementResolution.lean:99` (`GodSections`), `:152` (`god`). Same divergence as `sectionsFunctorAdditive`: the additivity instance carries the lake's evaluation `F ↦ F(U)`, not Stacks' sections of the Godement presheaf, whose product is additive by structure.
- `godementSectionsComplex` — **divergent**: `CechDerivedEffaceability/GodementResolution.lean:152` (`god`), `:461` (`homotopyMap`), `:558` (`homotopyMap_id`). Here we map the lake's **canonical complex** (Part 92) through the evaluation; in Stacks one takes the **Cech complex** of the `god` presheaf and proves it contractible. The degree-0 terms differ (stalks versus sections over subopens), and so do the higher degrees.
- `godementCohomologyObj` — **absent**: `CechDerivedEffaceability/GodementResolution.lean:598` (`isZero_cechCohomology_god`) — **another route**. Stacks defines **no** Godement cohomology group: it uses the `god` presheaf to establish the effaceability of the Cech δ functor (Stacks 01EN), and proves that the Cech cohomology of `god` vanishes in positive degree. Here `Hⁿ_God(U,F)` is the homology of the complex of sections: the definition exists here, not in Stacks. The statement is **declared absent** in Stacks, and we keep it.
- `godementSectionsComplex_X` — **absent**: none. A definitional re-indexing towards the notations of Parts 89-92; no counterpart. The statement is **declared absent** in Stacks, and we keep it.
- `godementSectionsComplex_d_zero` — **absent**: none. Likewise: Stacks defines no Godement differential (it has the Cech complex, not a canonical complex). The statement is **declared absent** in Stacks, and we keep it.
- `exact_app_toGodement_godementCanonicalDZero` — **absent**: `CechDerivedEffaceability/GodementResolution.lean:461` (`homotopyMap`) and `:558` (`homotopyMap_id`) — **another route**. The exactness of step B **evaluated at an open** has no counterpart in Stacks; Stacks proves the exactness of the Cech complex of `god` through a **contracting homotopy** (`homotopyMap`, `homotopyMap_id`). Two routes to one exactness: ours is pointwise and free; Stacks' is global on the Cech complex. The statement is **declared absent** in Stacks, and we keep it.
- `godementZerothCohomologyIso` — **partial**: `CechDerivedEffaceability/GodementResolution.lean:185` (`godUnit`), `:197` (`godUnit_app_apply`), `:204` (`mono_godUnit`). Stacks has the **same mechanism** — the inclusion of a section and of its restrictions, whose component indexed by `V` is the identity — and draws a **mono** `M ⟶ god R M` from it. Our version draws an **iso** `F(U) ≅ H⁰_God(U,F)` from it, on different objects.

## References

* [God58] R. Godement, *Topologie algébrique et théorie des faisceaux*,
  Hermann 1958, Chap. II §5.1 (definition), Th. 5.2.1 (acyclicity).
-/

universe u

namespace Grothendieck.SheafCohomology_en

open CategoryTheory CategoryTheory.Limits Opposite

-- **OK-CONSUMER sibling**: the declarations `sectionsFunctorAdditive`
-- (with its `Additive` instance), `godementSectionsComplex`,
-- `godementCohomologyObj`, and `godementSectionsComplex_X` are imported
-- from `Grothendieck.SheafCohomology.Godement` (FR) and accessed in this
-- namespace as `Grothendieck.SheafCohomology.sectionsFunctorAdditive`,
-- `Grothendieck.SheafCohomology.godementSectionsComplex`,
-- `Grothendieck.SheafCohomology.godementCohomologyObj`, and
-- `Grothendieck.SheafCohomology.godementSectionsComplex_X`. We do not
-- redeclare them here to keep bodies byte-identical with FR (the
-- OK-CONSUMER i18n invariant of [docs/lean/i18n-sibling-patterns.md]).
--
-- **Part 95, brick 1, landed in the FR twin of this module**: the Godement
-- cohomology `Hⁿ_God(U, F)` is now *named* — it is the homology in degree
-- `n` of the complex of sections `Γ(U, C^●F)` of the canonical complex
-- (Part 92). The sections functor is written by hand (`F ↦ F.obj (op U)`,
-- additive fieldwise), so the definition carries no dependency on an
-- uncertain Mathlib instance name at the pin. The canonical complex maps
-- were subsequently constructed in Parts 96–97. A conditional long exact
-- sequence for presheaves is assembled in the FR module; comparison with
-- derived sheaf cohomology remains open.
--
-- **Part 95, brick 2, landed in the FR twin (2026-10-19)**: the zeroth
-- Godement cohomology is the group of sections —
-- `godementZerothCohomologyIso : godementCohomologyObj U F 0 ≅ F.obj (op U)`
-- for `F` a sheaf, proved WITHOUT sheafification. Comparison with derived
-- sheaf cohomology is a separate question. The three moves, named in FR:
-- (1) `exact_app_toGodement_godementCanonicalDZero` — Part 91's step-B
-- exactness evaluated at `U`, via `Functor.exact_tfae` and the pointwise
-- evaluation functor (`evaluationPreservesLimits`,
-- `evaluation_preservesColimits`) — no stalks, no AB5;
-- (2) the evaluated unit is mono (Part 90, `mono_iff_mono_app`);
-- (3) the kernel lift `F(U) ⟶ ker d⁰(U)` is epi (exactness) and mono
-- (composition over the evaluated unit), hence an iso in balanced
-- `AddCommGrpCat`.

end Grothendieck.SheafCohomology_en
