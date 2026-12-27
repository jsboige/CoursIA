/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Grothendieck.GodementComplex

/-!
# The Godement complex: iterating the canonical step at all degrees

Part 92 — the named frontier of Parts 90 and 91. Part 89 posed the
**canonical step** `godementStep f = cokernel.π f ≫ toGodement (coker f)` and
its null-composition `f ≫ godementStep f = 0`; Parts 89-90 derived from it the
differentials `d⁰` and `d¹` with `d⁰ ≫ d¹ = 0`; Part 91 established the
exactness of the beginning (`exact_toGodement_godementCanonicalDZero`). This
module iterates the step **at all degrees** and assembles the result as a
`CochainComplex` object [God58, Chap. II §4.1].

## The chain of differentials

1. `godementDChain F`: the chain of differentials as a sequence of arrows
   (`Arrow`), by recursion on the degree — degree `n + 1` is the canonical
   step of the degree-`n` arrow: `d^{n+1} := godementStep dⁿ`. This is the
   exact iteration of the construction of [God58], each arrow passing through
   the cokernel of the previous one — the contrast with Part 87: the iterated
   unit sequence is **not** a complex, the canonical-step one is.
2. `godementCanonicalObj F n` and `godementCanonicalD F n`: the degree-`n`
   term and the differential `X n ⟶ X (n+1)` extracted from the chain, with
   `rfl` lemmas calibrating them on the notations of Parts 89-90
   (`godementCanonicalD_zero`, `godementCanonicalD_one`,
   `godementCanonicalD_succ`).
3. `godementCanonicalD_comp_zero`: **null-composition at every degree** —
   `dⁿ ≫ d^{n+1} = 0` for all `n`, immediate instance of
   `comp_godementStep_zero` (Part 89) applied at degree `n`.
4. `godementCanonicalComplex F`: the assembly as a `CochainComplex` indexed by
   `ℕ`, via Mathlib's canonical constructor `CochainComplex.of`, with
   interface lemmas `godementCanonicalComplex_X_zero`,
   `godementCanonicalComplex_d_zero`, `godementCanonicalComplex_d_one`.
5. `toGodement_comp_godementCanonicalD`: the start of the augmented complex —
   `μ ≫ d⁰ = 0`, restating Part 89 in the iterated notations.

## Functoriality in `F` (Parts 96-97)

`godementCanonicalComplexMap`: for a morphism of presheaves `η : F ⟶ G`, the
morphism of canonical complexes — the frontier named by Part 95 (Part 92 had
posed the object, not the action on morphisms). The recursion carries the
whole square state (an `Arrow`-morphism: the two verticals and their
commutation), because `cokernel.map` takes the right vertical **as data** —
the naive recursion is circular. Identity is respected
(`godementCanonicalComplexMap_id`); composition is posed since Part 97
(`godementCanonicalComplexMap_comp`) — functoriality in `F` is complete.
**Not posed**: the long exact sequence (Part 95, brick 3), for the
functoriality of Godement cohomology.

## What this Part poses vs. what it leaves open

**Posed**: the recursion `d^{n+1} = godementStep dⁿ` at all degrees, the
null-composition `dⁿ ≫ d^{n+1} = 0` for all `n`, and the object
`godementCanonicalComplex : CochainComplex … ℕ` — the canonical Godement
resolution now exists **as a complex object**, not merely as a sequence of
arrows pinned degree by degree.

**Not posed** — named frontier of Part 93: **acyclicity**
`Hⁿ(C⁰) = 0` for `n ≥ 1` ([God58] II Th. 5.2.1). It will require exactness at
every degree — that is, the iteration of
`exact_toGodement_godementCanonicalDZero` (P91, not yet merged) along the
chain — and then the passage to homology. The augmented complex
`F ⟶ C⁰F ⟶ C⁰(coker μ) ⟶ ⋯` as a **resolution** of `F` (the
quasi-isomorphism) follows acyclicity and is not approached here.

## References

  - R. Godement, *Topologie algébrique et théorie des faisceaux* [God58],
    Chap. II §4.1. The canonical resolution assembled as a cochain complex —
    the pattern posed in this module.
  - R. Godement, *Topologie algébrique et théorie des faisceaux* [God58],
    Chap. II §5. Acyclicity `Hⁿ(C⁰F) = 0` for `n ≥ 1` — named frontier of
    Part 93.

## Stacks correspondence (the "complex" group — #29220)

Reading of `AxiomMath/Stacks` at commit `f56a316d` (2026-11-18), over the
**local tree** `StacksFrontier/Topology/Sheaves/` — 1,756 `.lean` files, all
present on disk — and over the seven files named after Godement or flasque
sheaves that live outside this folder (2,934 lines, read through `git show`
on a partial clone). The paths of the table are relative to
`StacksFrontier/Topology/Sheaves/`: `Basic.lean`, `Stalk.lean` and
`StalkHomotopy.lean` are those of `Cohomology/GodementResolution`, and
`GodementBoundedBelowResolution.lean` is read from `StacksFrontier/`. In the
two paragraphs that follow the table, paths are written in full, from
`StacksFrontier/Topology/Sheaves/` or, for the two files outside this
folder, from `StacksFrontier/`. The classification criterion is the
**content**, never the name alone: "covered" — Stacks states the same fact,
a framework gap does not downgrade; "partial" — same content, other form or
other route; "absent" — no named statement in the read perimeter, the
counterpart cited in parentheses; "divergent" — same word, two objects (none
here).

The **81 public statements** of the module are classified one by one; the
`private` lemma `jointlyReflectIsomorphisms_evaluationPresheaf` is an
implementation brick, with no counterpart to classify at Stacks.

| Statement | Class | Stacks referent | What our version adds |
|---|---|---|---|
| `godementDChain` | partial | `Cohomology/GodementResolution/Basic.lean:329` `resolutionComplex`; `Cohomology/GodementResolution/Basic.lean:429` `godementSimplicial_left_obj` | at Stacks the complex is the Moore complex (alternating faces) of the Godement cosimplicial object and the degree-`n` term is the iterate `(f_* f^*)^{n+1}` (`Basic.lean:482` `godementComplexEvalIso`); here the chain is a sequence of arrows (`Arrow`) defined by recursion on the degree, each arrow passing through the cokernel of the previous one (`d^{n+1} = godementStep dⁿ`) |
| `godementCanonicalObj` | partial | `Basic.lean:482` `godementComplexEvalIso` | the degree-`n` term is the iterate `(f_* f^*)^{n+1} F` at Stacks; here it is `C⁰` of the cokernel of the previous differential — same content, other route, without comonad or ringed space |
| `godementCanonicalD` | partial | `Basic.lean:329` `resolutionComplex` | the differential of the Godement complex is, at Stacks, an alternating face of the Moore complex; here it is the **canonical step** applied to the previous differential |
| `godementCanonicalObj_zero` | absent | — (no counterpart: an `rfl` calibration between two notations of the lake) | the `rfl` lemma identifying the degree-0 stage with the Godement presheaf of `F`; at Stacks the degree-0 term is not defined by recursion, the equality has no object |
| `godementCanonicalObj_succ` | absent | — (idem) | the `rfl` lemma of the recursion on terms; Stacks' iterate has no equality to calibrate |
| `godementCanonicalD_zero` | absent | — (idem) | the `rfl` calibration between the chain's differential and the notation `d⁰` of Part 89; Stacks has no double notation to reconcile |
| `godementCanonicalD_one` | absent | — (idem) | the `rfl` calibration between the chain's differential and the notation `d¹` of Part 90; Stacks has no double notation to reconcile |
| `godementCanonicalD_succ` | absent | — (closest counterpart: `StalkHomotopy.lean:155` `godementSimplicial_δ`) | the recursion formula `d^{n+1} = godementStep dⁿ`; at Stacks the differentials are the faces `δ` of the cosimplicial object, given in one stroke |
| `godementCanonicalD_comp_zero` | partial | `Basic.lean:466` `godementComplex` (null-composition is carried by the type `CochainComplex`) | the null-composition **proved** at each degree, for the recursion `d^{n+1} = godementStep dⁿ` |
| `toGodement_comp_godementCanonicalD` | partial | `Basic.lean:337` `resolutionAugmentationCondition`; `Basic.lean:475` `godementAugmentation` | at Stacks the null-composition of the augmentation with `d⁰` is a condition **posed** on an arbitrary augmented cosimplicial object of endofunctors; here it is **proved** for the unit `μ = toGodement F`, on presheaves of abelian groups |
| `godementCanonicalComplex` | partial | `Basic.lean:466` `godementComplex`; `Basic.lean:329` `resolutionComplex` | the assembly as a `CochainComplex` indexed by `ℕ`, at the **presheaf** level of abelian groups, without ringed space or sheaf of modules — the form the next parts consume (stalks, flasqueness) without sheafification |
| `godementCanonicalComplex_X` | absent | — (closest counterpart: `Basic.lean:482` `godementComplexEvalIso`) | the `rfl` interface between the assembled complex and the chain of terms; at Stacks the term is the iterate, the equality has no object |
| `godementCanonicalComplex_X_zero` | absent | — (idem) | the `rfl` interface identifying stage 0 of the assembled complex with the Godement presheaf of `F` |
| `godementCanonicalComplex_d` | absent | — (idem) | the `rfl` interface identifying the differential of the assembled complex with that of the chain |
| `godementCanonicalComplex_d_zero` | absent | — (idem) | the `rfl` interface of degree 0 of the assembly |
| `godementCanonicalComplex_d_one` | absent | — (idem) | the `rfl` interface of degree 1 of the assembly |
| `stalk_exact_godementCanonicalD` | **covered** | `StalkHomotopy.lean:520` `homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)); `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (clause (3)) | degree `n` **isolated** — the short complex of the images of `dⁿ` at a stalk is exact — with no sheaf hypothesis, on presheaves of abelian groups |
| `isZero_stalk_homology_godementCanonicalComplex` | **covered** | `StalkHomotopy.lean:520` `homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)); `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (clause (3)) | the isolated reading `Hⁿ = 0` degree by degree, in the unconditional form the next parts reuse; Stacks' statement bears on the augmented complex of a single sheaf |
| `isFlasque_godementCanonicalComplex` | **covered** | `Basic.lean:499` `isFlasque_godementComplex`; `Basic.lean:276` `isFlasque_iterate_modulePullbackPushforward` (0FKS: every term is a flasque module) | flasqueness **stage by stage** at the presheaf level (`TopCat.Presheaf.IsFlasque`), for the construction by canonical steps, without sheafification |
| `godementStep_map` | partial | `StalkHomotopy.lean:155` `godementSimplicial_δ`; `StalkHomotopy.lean:165` `godementSimplicial_σ` | the naturality of the canonical step for an **arbitrary commutative square** of presheaves, obtained through `cokernel.map`; at Stacks it comes from the fact that faces and degeneracies are natural transformations of the Godement comonad (`Basic.lean:416` `godementComonad`, `:422` `godementSimplicial`) |
| `cokernel_map_self_id` | absent | — (no counterpart: a brick of the cokernel route) | a brick of the cokernel route — the identity of the morphism induced on the cokernel of an identity square, proved by `cokernel.map_id`; Stacks does not build through cokernels |
| `godementDChainMap` | partial | `Basic.lean:466` `godementComplex` (the action on morphisms is carried by the functor structure); `Basic.lean:518` `exists_functorial_flasque_godementComplex` | the action on arrows **written out**: an `Arrow` morphism at each degree, whose recursion carries the two verticals and their commutation as data (without self-reference) |
| `godementDChainMap_zero_right` | absent | — (no counterpart: a reading of the recursive definition) | the right vertical of the action at degree 0, read off the definition; Stacks holds the action from the functor structure |
| `godementDChainMap_succ_right` | absent | — (idem) | the right vertical of the action at degree `n + 1`, read off the recursive definition |
| `godementCanonicalMap` | partial | `Basic.lean:466` `godementComplex` (the action on morphisms is carried by the functor structure) | the morphism of each term, **defined explicitly** degree by degree by the recursion, where Stacks holds it from the functoriality of the iterate |
| `godementCanonicalMap_zero` | absent | — (no counterpart: a reading of the definition) | the arrow of the action at degree 0, read off the definition (`rfl`) |
| `godementCanonicalD_map` | partial | `Basic.lean:466` `godementComplex` (commutation with the differential is carried by the type `CochainComplex`) | the commutation with the differential **proved** degree by degree, for the lake's explicit definition |
| `godementCokernelMap` | absent | — (no counterpart: a brick of the cokernel route) | the morphism induced on the cokernels of the differentials — an intermediate of the recursion by canonical steps, with no object at Stacks |
| `godementCanonicalMap_succ_two` | absent | — (no counterpart: a reading of the definition) | the arrow of the action at degree `n + 2`, read off the definition (`rfl`) |
| `godementCanonicalMap_one` | absent | — (idem) | the arrow of the action at degree 1, read off the definition |
| `godementCanonicalComplexMap` | partial | `Basic.lean:466` `godementComplex`; `Basic.lean:518` `exists_functorial_flasque_godementComplex` (0FKS: the functorial complex with flasque terms) | the morphism of complexes **assembled** from the term arrows, on presheaves of abelian groups |
| `godementCanonicalComplexMap_f` | absent | — (no counterpart: a reading of the definition) | the degree-`n` component of the morphism of complexes, read off the assembly (`rfl`) |
| `godementCanonicalMap_id` | partial | `Basic.lean:466` `godementComplex` (identity is carried by the functor structure) | the identity law **proved** by recursion on the degree, for the lake's explicit definition |
| `godementCanonicalComplexMap_id` | partial | `Basic.lean:466` `godementComplex` (identity is carried by the functor structure) | the identity law at the level of the assembled complexes |
| `cokernel_map_comp` | absent | — (no counterpart: a brick of the cokernel route) | the composition of the morphisms induced on the cokernels of two composable squares, proved by the universal property of the cokernel (`Cofork.IsColimit.hom_ext`); with no object at Stacks |
| `godementCanonicalMap_comp` | partial | `Basic.lean:466` `godementComplex` (composition is carried by the functor structure) | the composition law **proved** degree by degree, the recursion paired with that of the identity |
| `godementCanonicalComplexMap_comp` | partial | `Basic.lean:466` `godementComplex` (composition is carried by the functor structure) | the composition law at the level of the assembled complexes |
| `godementHomApp_zero_mor` | absent | — (closest counterpart: `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | the **applied** form — on a section, over an open, through the stalk functor; Stacks states the preservation of zero morphisms for the Godement complex functor, without the layer of sections |
| `godementMapHom_zero` | **covered** | `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex` (outside `Topology/Sheaves/`) | degree 0 alone, isolated, on presheaves of abelian groups |
| `godementFunctor_preservesZeroMorphisms` | **covered** | `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex` (outside `Topology/Sheaves/`) | the instance for the functor `C⁰` alone (degree 0), with no sheaf hypothesis |
| `godementHomApp_surjective_of_epi` | absent | — (no named statement at Stacks says that `f_* f^*` preserves epimorphisms; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation`) | surjectivity **on sections**: each component is surjective on the stalk, and a preimage component by component is a Godement section — the freedom of the product of germs |
| `epi_godementMapHom_of_epi` | absent | — (idem) | the categorical ascent: `C⁰ φ` is an epimorphism for every epimorphism `φ` of presheaves |
| `comp_app_godementMapHom` | absent | — (closest counterpart: `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | the null-composition of the `C⁰`-image of a short complex, **read on sections** — a consequence of the preservation of zero morphisms and of composition, which Stacks does not write at this level |
| `exact_godementHomApp` | absent | — (no named statement at Stacks says that `f_* f^*` preserves exactness through a short complex; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation`) | the exactness of the `C⁰`-image of a short complex of presheaves, **on sections**: every section whose image vanishes admits a preimage |
| `exact_app_godementMapHom` | absent | — (idem) | the same exactness, as a short complex of abelian groups evaluated over an open |
| `shortExact_app_godementMapHom` | absent | — (idem) | the short exact sequence of the sections of the `C⁰`-image, over an open |
| `shortComplex_app_zero` | absent | — (no named statement at Stacks on the evaluation of a short complex of presheaves over an open) | the evaluation over an open of a short complex of presheaves is a short complex: a computation brick of the lake |
| `parallelPair_comp_zero_eval` | absent | — (closest counterpart: `Cohomology/MayerVietoris/ColimitDescent.lean:64` `jointlyFaithful_evaluation`) | the evaluation over an open of the parallel pair `(g, 0)`: a brick for transporting limits, with no corresponding statement at Stacks |
| `parallelPair_zero_comp_eval` | absent | — (idem) | the evaluation over an open of the parallel pair `(0, f)`: the same brick, for the other orientation |
| `kernel_ι_app` | absent | — (idem) | the kernel injection, transported through the isomorphism `limitObjIsoLimitCompEvaluation`: a computation brick |
| `cokernel_π_app` | absent | — (idem) | the cokernel projection of the pair `(0, f)`, transported through `colimitObjIsoColimitCompEvaluation`: a computation brick |
| `cokernel_π_app'` | absent | — (idem) | the cokernel projection of the pair `(f, 0)`: the same brick, for the other orientation |
| `shortComplex_exact_iff_app` | partial | `Cohomology/MayerVietoris/ColimitDescent.lean:71` `shortComplex_exact_of_pointwise`; `Cohomology/MayerVietoris/ColimitDescent.lean:64` `jointlyFaithful_evaluation` | the **equivalence** between exactness and exactness over every open, for a short complex of presheaves of abelian groups — Stacks states the sufficient direction, derived from the same generic equivalence of the evaluation functors |
| `shortExact_map_godementFunctor` | absent | — (no named statement at Stacks says that `f_* f^*` preserves short exact sequences; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | the short exact sequence image under `ShortComplex.map godementFunctor`, at the level of presheaves |
| `godementCanonicalMap_comp_zero_zero` | absent | — (closest counterpart: `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | the nullity of the stage arrows at degree 0, in the construction by canonical steps: the `C⁰`-image of a short complex is a short complex |
| `godementDChainMap_succ_left` | absent | — (no counterpart: a reading of the recursive definition) | the left vertical of the action at degree `n + 1`, read off the definition |
| `godementCokernelMap_comp` | absent | — (no counterpart: a brick of the cokernel route) | the nullity of the arrows induced on cokernels, under the hypothesis of nullity at the next degree — the link of the recursion in the route by canonical steps |
| `godementCokernelMap_comp_rank_one` | absent | — (idem) | the rank-1 case of the same nullity, written on `cokernel.map` |
| `godementCanonicalMap_comp_zero_one` | absent | — (closest counterpart: `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | the nullity of the stage arrows at degree 1 |
| `godementCanonicalMap_comp_zero` | absent | — (idem) | the nullity of the stage arrows at every degree `n` |
| `shortExact_godementMapHom` | absent | — (no named statement at Stacks says that `f_* f^*` preserves short exact sequences; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | the short exact sequence of the `C⁰`-images, at the presheaf level, with no sheaf hypothesis |
| `shortExact_stalk_godementMapHom` | absent | — (no named statement at Stacks says that `f_* f^*` preserves short exact sequences; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3)); the transport of exactness at a stalk is `Modules/Exactness.lean:77` `exact_iff_stalkShortComplex_exact` and `Sheaf/Abelian.lean:75` `shortExact_of_stalk`) | the short exact sequence of the `C⁰`-images, **read at a stalk** |
| `shortExact_stalk_godementCanonicalMap_zero` | absent | — (no named statement at Stacks says that `f_* f^*` preserves short exact sequences; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3)); the computation `Stalk.lean:156` `singleConstantHomotopyEquiv` bears on the Moore complex of a **constant** cosimplicial object, reduced to the complex concentrated in degree `0`, not on the `C⁰`-image of a short exact sequence) | the degree-0 row of the canonical complexes, read at a stalk — the same statement as the previous one, in the notations of the assembled complexes |
| `shortExact_godementCanonicalObj_zero` | absent | — (no named statement at Stacks says that `f_* f^*` preserves short exact sequences; closest counterpart, other content: `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | the degree-0 row of the canonical complexes, at the level of presheaves |
| `godementUnits_pullback` | absent | — (closest counterpart: `Basic.lean:475` `godementAugmentation`, the Godement unit) | the **square of the units** is a pullback square, on sections: under `Mono (toGodement S.X₃)`, every section of `S.X₂` whose unit is the image of a Godement section of `S.X₁` lifts |
| `godementUnits_pullback_unique` | absent | — (idem) | the uniqueness of the lift — the injectivity of `S.f` **on sections**, which asks only for `f` mono |
| `godementUnits_pullback_res` | absent | — (idem) | the compatibility of the square of the units with the **restriction** to a smaller open: the pair (lift, unit) restricts to the expected pair |
| `godementUnits_pullback_res_unique` | absent | — (idem) | the uniqueness of the restricted lift, among the sections that satisfy the first equation |
| `isPullback_godementUnits` | absent | — (no named statement at Stacks says that the square of the units is cartesian; closest counterpart: `Basic.lean:475` `godementAugmentation`, the Godement unit, and — on the presheaf side — `Cohomology/CechDerivedEffaceability/GodementResolution.lean:204` `mono_godUnit`, the unit of a presheaf of modules, which is mono) | the **global square of the units**: an `IsPullback` in the category of presheaves of abelian groups, deduced from the fibre bijection of Part 104 through the joint reflection of limits by the evaluations |
| `mono_cokernelMap_godementUnits` | **covered** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:84` `mono_cokernel_map_of_exact` (Tag 010H, "Moreover" mono clause); the organ applied is `Abelian.mono_cokernel_map_of_isPullback` of the pinned Mathlib | generic form in any abelian category at Stacks, **instantiated** here on the ladder of the units: top row `S` exact, bottom row `C⁰S` with `T.f = godementMapHom S.f` mono by `godementMapHom_mono` (Part 86), right-hand column `toGodement S.X₃` mono by `hsep`, squares commutative by `toGodement_naturality`; the cartesian square of Part 106 is the lake's route, and the monicity there comes from `Abelian.mono_cokernel_map_of_isPullback` — the content is Stacks's, the instance is the lake's |
| `mono_godementCanonicalMap_one` | partial | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:84` `mono_cokernel_map_of_exact` (the mono half of the cokernel ladder, Tag 010H, instantiated at row `mono_cokernelMap_godementUnits`); the transport by `C⁰` is the lake's own fact `godementMapHom_mono` (`GodementMono.lean:97`, Part 86) | the **mono** half of the short exact sequence of the stages at rank `1` — the arrow `C⁰(coker μ₁ → coker μ₂)` is injective —: a composition of two facts, the monicity of `coker μ₁ → coker μ₂` (instance of Tag 010H, row `mono_cokernelMap_godementUnits`) then its image by `C⁰`, mono by `godementMapHom_mono` (`godementCanonicalMap_one` is an `rfl`) — the step `1` that Stacks does not state (it obtains the exactness of the complex of a single sheaf through a homotopy on stalks) |
| `godementUnitsSnakeInput` | partial | `StacksFrontier/Algebra/Homology/ShortComplex/SnakeLemmaExactRows.lean:54` `snakeInputOfExactRows` (+ `:103` `snake_lemma_of_exact_rows`, Tag 010H "complete", Tag 07JW; read in `AxiomMath/Stacks` at commit `0fda2261`); the organ applied is `ShortComplex.SnakeInput` of the pinned Mathlib (`Algebra/Homology/ShortComplex/SnakeLemma.lean:64`), which the Stacks code **registers as Tag 010H** (`StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean:9`, `add_to_stacks 010H`), with its model instance `CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean:144` | the generic construction of the snake input from two exact rows is named at Stacks; here the **concrete instance** on the diagram of the units — rows `S` and `C⁰S`, vertical `μ₁ μ₂ μ₃`, columns of kernels and cokernels read term by term, with the limit and colimit proofs of the two cokernel rows |
| `epi_cokernelMap_godementUnits` | **covered** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:113` `epi_cokernel_map_of_epi` (Tag 010H, "Moreover" epi clause) | generic form in any abelian category at Stacks, **instantiated** here on the ladder of the units, where `Epi (C⁰ g)` comes from the short exactness of the image `C⁰S` (rows 169-172): the content is Stacks's, the instance is the lake's |
| `shortExact_cokernelMap_godementUnits` | **covered** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (Tag 010H, the form consumed by Tag 08AG); monicity `:84` `mono_cokernel_map_of_exact`; median exactness `StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean:109` `Exact.exact_cokernelShortComplex` (Tag 08N6 (2)) | Stacks states the short exact sequence of the cokernels of a ladder of **short exact sequences** with `γ` mono; here the ladder of the units (`S` short exact, `C⁰S` short exact by the `C⁰`-image facts, `μ₃` mono): the content is Stacks's, the instance is the lake's. The lake reads the median exactness through the snake (`L₃_exact`), where the Stacks file avoids building the snake input (recursion and refinements) |
| `map_godementFunctor_cokernelMapUnits` | absent | — (no counterpart: reading of the definition) | the sequence of the stages at step `1` **is** the image by `C⁰` of the sequence of the cokernels of the units — an `rfl` calibration between the notations of the stage arrows and those of the cokernel arrows |
| `shortExact_godementCanonicalObj_one` | partial | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (the cokernel-sequence half, Tag 010H); no named statement at Stacks says that the image by `f_* f^*` of a short exact sequence is short exact degree by degree (rows 149-162) | a composition of two facts: the sequence of the cokernels of the units, short exact by Tag 010H (instantiated), then its image by `C⁰`, short exact by the lake's own fact that `C⁰` preserves short exact sequences (rank `0`, Part 99) — the step `1` that Stacks does not state |
| `shortExact_of_cokernelData_of_lift` | partial | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (Tag 010H), read in `AxiomMath/Stacks` at commit `0fda2261` | the generic chase in `AddCommGrpCat`: short exactness of the cokernels under **lifting of the cocycles**, monicity being a conclusion rather than a hypothesis — the elementary form of Tag 010H for abelian groups |
| `shortExact_stalk_cokernelMap_godementCanonicalD` | absent | — (no named statement at Stacks on the cokernels of the differentials of the canonical resolution; the stalk homotopy counterpart: `Cohomology/GodementResolution/StalkHomotopy.lean:520/558`) | the sequence of the cokernels of the differentials, short exact at the stalk, with cocycles lifted through the **previous** stage |
| `map_godementFunctor_cokernelMap` | absent | — (no counterpart: a reading of the definition) | the sequence of the stages at step `n + 2` **is** the image by `C⁰` of the sequence of the cokernels of the differentials at degree `n` — a `rfl` recalibration |
| `shortExact_map_godementFunctor_of_stalk` | absent | — (no named statement at Stacks; framework counterpart: `Modules/Exactness.lean:77` `exact_iff_stalkShortComplex_exact`, in sheaves of modules) | `C⁰` carries a **stalkwise** short exact sequence to a short exact sequence of presheaves, because `G(F)(U) = ∏_{x ∈ U} F_x` sees only the stalks |
| `shortExact_godementCanonicalObj` | partial | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (the cokernel-sequence half, Tag 010H); no named statement of Stacks says that the image by `f_* f^*` of a short exact sequence is short exact degree by degree (rows 149-162) | **the hard target, at every degree `n`**, in its verbatim conclusion and **without** the hypothesis `hres`: strong induction over three stages, by the stalk route and the transport by `C⁰` |

**Count**: 8 covered, 21 partial, 52 absent — over 81 public statements.

**Re-reading of the three last rows (2026-12-06, commit `0fda2261`).** The four
files which, in the whole repository, name `godementComplex`,
`godementAugmentation` or `godementComonad`, all lie in the read perimeter;
none contains `IsPullback`, `ShortExact` or `cokernel`. The four files
outside `Topology/Sheaves/` which mix "godement" with `ShortExact` or
`cokernel` are files of the cotangent complex and of descent — resolutions of
a comonad or of a monad in commutative algebra, unrelated to the Godement
complex of a sheaf. Part 106 takes up no proof of Stacks: it establishes what
is missing at Stacks.

**Re-reading of the five rows of Part 107 (2026-12-07, commit `0fda2261`).** The
counterparts of these five rows were re-read in the **Lean code of the Stacks
project** (`AxiomMath/Stacks`, commit `0fda2261`), not in Mathlib:
`StacksFrontier/Algebra/Homology/ShortComplex/SnakeLemmaExactRows.lean` builds the
snake input from two exact rows (`snakeInputOfExactRows`,
`snake_lemma_of_exact_rows`, Tag 010H);
`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean` carries
`mono_cokernel_map_of_exact`, `epi_cokernel_map_of_epi` and
`shortExact_cokernelShortComplex` (Tag 010H, the form consumed by Tag 08AG);
`StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean` registers Mathlib's snake
lemma as Tag 010H (`add_to_stacks`) and carries the median exactness of the cokernel
complex (Tag 08N6 (2)). The first classification of these five rows called them all
`absent`: the re-reading at the source corrects four of them — the epi half and the
short exact sequence of the cokernels of the units are **instances** of named
statements of Stacks (`covered`), the snake input and step `1` of the stages are
compositions (`partial`); only the `rfl` calibration is left without counterpart.

**Re-reading of the two rows of the blind spot (2026-12-25, commit `0fda2261`).** The
two rows reported in Part 106 are re-read in the **Lean code of the Stacks
project** (`AxiomMath/Stacks`, commit `0fda2261`), file
`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean`:
`mono_cokernel_map_of_exact` (line 84, Tag 010H) asks for the top row exact,
`T.f` mono and `γ` mono, and concludes `Mono (cokernel.map α β f T.f comm₁.symm)`.
`mono_cokernelMap_godementUnits` is its **instance** on the ladder of the units
(`S` exact, `T = C⁰S` with `T.f = godementMapHom S.f` mono by `godementMapHom_mono`,
`γ = toGodement S.X₃` mono by `hsep`, squares by `toGodement_naturality`): it moves
`absent` → `covered`, like the epi half at row 181.
`mono_godementCanonicalMap_one` is the **composition** of that instance and of the
transport `godementMapHom_mono` (`godementCanonicalMap_one` is an `rfl`): it moves
`absent` → `partial`, like `shortExact_godementCanonicalObj_one` at row 184.
The count moves to 8 covered, 21 partial, 52 absent. The other earlier rows
were not re-read here.

**Framework gaps, stated.** Stacks works with **sheaves of modules on a
ringed space** (`X : RingedSpace`,
`Cohomology/GodementResolution/Basic.lean:411`;
`SheafOfModules (structureSheafRing X)`); the lake works with **presheaves
of abelian groups** on the topology of opens. The two "Godement complexes"
are not the same object: at Stacks, the complex `godementComplex` is the
Moore complex of the cosimplicial object of the Godement comonad
(`Cohomology/GodementResolution/Basic.lean:466`), with degree-`n` term the
iterate `(f_* f^*)^{n+1}` (`Cohomology/GodementResolution/Basic.lean:482`);
here, each differential is the **canonical step** `godementStep` of the
previous one. Clauses (3) and (5) of tag 0FKS bear on the augmented complex
of **a single sheaf**: they say nothing about a short exact sequence of
sheaves and its images. The verdict says "covered / partial / absent" **with
this line in place**; it does not say "importable equivalent" — importing
`StacksFrontier` stays out of scope.

**What Stacks does not state, measured.** No line of the 13 files of
`Topology/Sheaves/` that mention Godement, nor of the seven files outside
this folder, combines "godement" with an epimorphism, a short exact sequence
or a short complex. At statement level, four declaration blocks mix the two
vocabularies; read one by one, none says that `C⁰` preserves epimorphisms:
`derivedδ_eq` (`Cohomology/CechDerivedComparison/Assembled.lean:433`)
identifies the connecting morphism of the Čech derived functor with that of
the derived category, for a short exact complex with a resolution;
`mono_godUnit`
(`Cohomology/CechDerivedEffaceability/GodementResolution.lean:200`) says
that the unit `godUnit R M` of the presheaf `god R M` is a monomorphism;
`hypotheses_godementRowAugmentation`
(`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:196`)
checks the `Hypotheses` of the Godement double complex of a bounded below
complex of sheaves, augmentation included; `augTrans_leftOp_app`
(`AlgebraicTopology/StandardResolution/Godement.lean:596`) is an `rfl` lemma
of the augmented standard resolution of a comonad. Three lines of the corpus
write the class `Mono`: the two instances `mono_godUnit`
(`Cohomology/CechDerivedEffaceability/GodementResolution.lean:200`,
`Cohomology/CechDerivedEffaceability/GodementAtFourUniverses.lean:230`) and
the generic lemma `rightDerivedPlus_deltaAxioms`
(`Cohomology/CechDerived/DerivedDeltaFunctor.lean:221`), which states the
δ-functor axioms of a right derived functor — among them "`R ⁰ F` preserves
the monomorphism of a short exact sequence". Of 446 declarations of
`Topology/Sheaves/` whose name contains `preserves`, six carry
`preservesEpimorphisms` in their name, and none has `f_* f^*` as its
functor: `closedPushforward_preservesEpimorphisms`,
`sheafCompose_ulift_preservesEpimorphisms`,
`liftSheafOfModulesFunctor_preservesEpimorphisms`,
`preservesEpimorphisms_evaluation_of_subsingleton`,
`openClassifierSections_preservesEpimorphisms` and
`preservesEpimorphisms_globalSections_of_isProfiniteStacks`. None of the 446
names Godement. 69 declarations of this folder name both a pullback and a
pushforward; 4 also carry `Exact`, `injective`, `surjective` or `mono` in
their name, and none names Godement. Outside this folder, the five
declarations whose name contains `preserves` all bear a
`preservesZeroMorphisms…` name, in
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean`
(`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:455`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:462`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:514`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:521`):
preservation of the zero morphism, never of an epimorphism. The preservation
of epimorphisms and of short exact sequences by `C⁰` is therefore classified
"absent": this is not a reading gap.
-/

universe u

open CategoryTheory Category Limits TopCat TopologicalSpace Opposite

namespace Grothendieck_en

variable {X : TopCat.{u}}

-- **OK-CONSUMER sibling**: the declarations `godementDChain`,
-- `godementCanonicalObj`, `godementCanonicalD`,
-- `godementCanonicalD_comp_zero`, `toGodement_comp_godementCanonicalD`, and
-- `godementCanonicalComplex` are imported from
-- `Grothendieck.GodementComplex` (FR) and accessed in the
-- `Grothendieck_en` namespace as `Grothendieck.godementDChain`,
-- `Grothendieck.godementCanonicalObj`, `Grothendieck.godementCanonicalD`,
-- `Grothendieck.godementCanonicalD_comp_zero`,
-- `Grothendieck.toGodement_comp_godementCanonicalD`, and
-- `Grothendieck.godementCanonicalComplex`. We do not redeclare them here to
-- keep bodies byte-identical with FR (the OK-CONSUMER i18n invariant of
-- [docs/lean/i18n-sibling-patterns.md]).

-- **The canonical complex**: with `d^{n+1} = godementStep dⁿ` at every
-- degree, the null-composition `dⁿ ≫ d^{n+1} = 0` (P89) makes the sequence of
-- canonical steps an actual `CochainComplex` — the condition the iterated
-- unit sequence of P87 provably fails.
--
-- **Part 93(b), assembly landed in the FR twin of this module**:
-- `Grothendieck.stalk_exact_godementCanonicalD` — the canonical complex is
-- exact at every stalk, at every degree: for every `n`, the stalk sequence
-- `CⁿFₓ₀ ⟶ C^{n+1}Fₓ₀ ⟶ C^{n+2}Fₓ₀` is exact at `C^{n+1}Fₓ₀`, with **no
-- sheaf hypothesis**. Every degree is the generic lemma
-- `stalk_exact_godementStep` at `f = dⁿ`, both assembly patterns —
-- `d^{n+1} = godementStep dⁿ` and `C^{n+2} = C⁰(coker dⁿ)` — being
-- definitional (`rfl`): the recurrence promised by Part 93(a) is the lemma
-- itself, no induction over `n` is needed.
--
-- **Part 93(b), homological reading landed in the FR twin**:
-- `Grothendieck.isZero_stalk_homology_godementCanonicalComplex` — the
-- homology of the canonical complex is zero at every stalk, for every
-- degree `n ≥ 1`, with **no sheaf hypothesis**. Three gestures: the stalk
-- short complex centered at `n` is exact (the assembly theorem in `n - 1`);
-- an exact short complex has zero homology; and the
-- `stalkFunctor_preservesHomology` instance transports this `IsZero` along
-- `ShortComplex.mapHomologyIso` — the homology of the stalk is the stalk
-- of the homology. **Why stalks and not the presheaf**: a presheaf with
-- all stalks zero need not be zero (non-separated) — stalkwise nullity is
-- the unconditional form. The sheaf corollary (nullity of `Hⁿ` in the
-- category of sheaves, [God58] II Th. 5.2.1) is the next frontier.
--
-- **Part 94, flabbiness of the canonical tower landed in the FR twin**:
-- `Grothendieck.isFlasque_godementCanonicalComplex` — every stage of the
-- canonical Godement complex is flasque, with **no hypothesis on `F`**
-- (step 1 of the "flabby resolution" reading of [God58] II Th. 5.2.1).
-- The three cases of the `godementCanonicalObj` recursion (degree 0,
-- degree 1, degree n+2) each reduce definitionally to `godementPresheaf`
-- of some presheaf, so the generic flabbiness `isFlasque_godementPresheaf`
-- (zero-extension of germ families: a family of germs on `V` lifts to any
-- open `U ⊇ V` by extending by zero outside `V`) covers the whole tower —
-- a three-case `exact`, no recursion to write. Calibrating note
-- (2026-10-18): Mathlib `TopCat.Presheaf.IsFlasque` does exist
-- (Topology/Sheaves/Flasque.lean) — the #2159 addendum c.6242821964
-- wrongly called it sheaf-only; the file carries both versions. The sheaf
-- corollary of [God58] II Th. 5.2.1 remains behind abelian sheafification,
-- absent from Mathlib at the pinned version (`sheafify`/`sheafifyStalkIso`
-- Type-valued only; `HasSheafify`/`HasSheafCompose (forget A)` hypotheses
-- with no instance for `(AddCommGrpCat, TopCat)`); the presheaf track —
-- stalk acyclicity (Part 93(b)), flabby stages (this Part) — advances
-- without it, and the flabby resolution (long exact sequence, Part 95+)
-- will consume the brick landed here.
--
-- **Part 96, functoriality in F landed in the FR twin**:
-- `Grothendieck.godementCanonicalComplexMap` — for every morphism of
-- presheaves `η : F ⟶ G`, a morphism of cochain complexes
-- `godementCanonicalComplex F ⟶ godementCanonicalComplex G` (the frontier
-- named by Part 95: Part 92 had posed the object, not the action on
-- morphisms). The difficulty is the **definition**, not the commutation:
-- the degree-`n + 2` arrow is `C⁰` of a cokernel arrow built by
-- `cokernel.map`, which takes the right vertical arrow **as data** — i.e.
-- the degree-`n + 1` arrow one is still defining. The naive recursion is
-- circular; it is broken by carrying the **whole square** as an
-- `Arrow`-morphism `godementDChain F n ⟶ godementDChain G n` (the pair of
-- the two verticals `f n`, `f (n + 1)` **and** the commutation of the
-- degree-`n` square) — the degree-`n + 1` square follows without any
-- self-reference, the right vertical becoming the left vertical of the
-- next one. The generic lemma `godementStep_map` factors the same
-- computation for the base square (the unit, via `toGodement_naturality`)
-- and for each iterated square. Identity is respected
-- (`godementCanonicalComplexMap_id`); composition is **not posed** — the
-- named frontier is now the pair (composition, long exact sequence) of
-- Part 95.
--
-- **Part 97, composition landed in the FR twin**:
-- `Grothendieck.godementCanonicalComplexMap_comp` — the second half of
-- functoriality in `F`: the morphism of complexes respects composition,
-- `map (η ≫ θ) = map η ≫ map θ`. The proof reuses the paired-induction
-- architecture of `godementCanonicalMap_id` verbatim (the induction
-- hypothesis carries both verticals `.left` / `.right` of the
-- `Arrow`-morphism state), with the generic lemma
-- `Grothendieck.cokernel_map_comp` playing exactly the role
-- `cokernel_map_self_id` played for the identity: stacked commutative
-- squares of cokernels compose, and `cokernel.map` of the composite is
-- the composite of the `cokernel.map`s — the composite verticals being
-- passed as **data** with their defining equations, substituted by
-- `subst` inside the lemma so that it applies to the goal's terms
-- verbatim, with no dependent rewriting through commutation witnesses.
-- With Part 96, functoriality in `F` is **complete**:
-- `F ↦ godementCanonicalComplex F`, `η ↦ godementCanonicalComplexMap η`
-- is a functor into cochain complexes. The named frontier is now the
-- long exact sequence alone (Part 95, brick 3).

--
-- **Part 98, exactness of `C⁰` landed in the FR twin**: `C⁰` preserves
-- epimorphisms (`epi_godementMapHom_of_epi`) and short exact sequences
-- **evaluated at every open** (`shortExact_app_godementMapHom`) — the mono
-- face was already closed by Part 86 (`godementMapHom_mono`,
-- `godementFunctor_preservesMonomorphisms`). The proof is the **pointwise
-- lifting through stalks**: a Godement section is a family of germs, every
-- property is tested component by component — surjectivity via
-- `epi_stalkFunctor_map_of_epi` (Part 93, stalk ⊣ skyscraper adjunction),
-- exactness via `stalkFunctor_map_exact` (Part 93). Nothing here needs
-- abelian sheafification: everything already holds at the level of
-- presheaves of discontinuous sections. The elementwise core
-- (`exact_godementHomApp`) lifts a `C⁰g`-annihilated section of `F₂`
-- germ by germ, via a per-component choice of preimages; the enabling
-- prerequisite `godementFunctor_preservesZeroMorphisms` (so that
-- `ShortComplex.map godementFunctor` makes sense) is landed for tranche 2.
-- **Not posed** — the named frontier: the degreewise SES of the canonical
-- complexes themselves (a `ShortExact` of complexes, not of presheaf
-- sections at one open); it needs the flabby lifting
-- (`epi_of_shortExact_of_isFlasqueSieves`, Part 82) or the separatedness
-- ladder — tranche 2, feeding Part 99 (long exact sequence assembly).
--
-- **Part 99, the pointwise exactness bridge and rank 0 landed in the FR
-- twin**: Mathlib (at the pin) does not provide "a short complex of
-- presheaves is exact iff its evaluated sequence of abelian groups is exact
-- at every open" — evaluation is not faithful (it cannot see the other
-- opens), so no reflection argument applies. The bridge
-- (`shortComplex_exact_iff_app`) is built by **homology**, without
-- transporting a diagram inside a `limit.π`: exactness is null homology
-- (`ShortComplex.exact_iff_isZero_homology`); `mapHomologyIso` identifies
-- the homology of `S.map (eval U)` with the evaluation of `S.homology`,
-- using preservation of finite (co)limits by evaluation; and
-- `Functor.isZero_iff` detects a zero functor object by object.
-- `IsZero.of_iso` transports nullity in both directions, avoiding dependent
-- rewrites of `parallelPair` diagrams. On top of it, **rank 0 of the iteration**
-- (`shortExact_map_godementFunctor`): a short exact sequence of presheaves
-- `S` yields a short exact sequence `S.map godementFunctor` — at the level
-- of natural transformations, not only open by open (Part 98); mono from
-- Part 86, epi and pointwise exactness from Part 98.
-- **Part 100 — rank `n + 1`: the short exact sequence of cokernels, the
-- separatedness ladder.** Iterating rank 0 requires the SES of cokernels
-- `0 → coker dⁿ_A → coker dⁿ_B → coker dⁿ_C → 0`, whose snake connector
-- `δ : ker dⁿ_C → coker dⁿ_A` must vanish. The mathematical point: the
-- seeding step is NOT free, and it fixes the hypothesis of the statement.
-- For `n ≥ 1`, `δ = 0` follows from the exactness of the canonical
-- resolution of the right term (`ker dⁿ = im d^{n-1}`): a cocycle of `C`
-- lifts one degree down through the epi of the SES at step `n - 1`, the
-- lift composed with `dⁿ` is zero, and the connector representative
-- cancels — a purely abelian argument. For `n = 0` one needs
-- `ker d⁰_{X₃} = 0`, i.e. **separatedness of the right term**: a
-- non-separated presheaf carries sections with zero stalks that keep `δ`
-- alive, and the general iteration is a **separatedness ladder** — seeded
-- by `Mono (toGodement S.X₃)` (separated in Godement's sense: stalks
-- separate sections; `IsSheaf` implies it via `mono_toGodement_of_isSheaf`,
-- Part 93 — Mathlib at the lake pin declares no
-- `TopCat.Presheaf.IsSeparated` class), carried on by the unconditional
-- exactness of the resolution (hypothesis `hres`, Part 93 stalk side).
-- The execution organ is Mathlib's snake lemma
-- (`Mathlib.Algebra.Homology.ShortComplex.SnakeLemma`, verified present at
-- the lake pin): a `SnakeInput (X.Presheaf AddCommGrpCat)` instance on the
-- stage SES's of steps `n` and `n + 1`, connector `S.δ` killed by
-- `cancel_epi` along `im d^{n-1}`, then `L₃_exact` closes the cokernel SES
-- and rank 0 iterates it into the stage SES of step `n + 1` — the stage
-- arrow `godementCanonicalMap (n + 2)` being `godementMapHom (cokernel.map …)`
-- by `godementDChainMap_succ_right` (an `rfl`). Posed as a maquette with
-- documented prover targets (`godementCanonicalMap_comp_zero`, easy — PROVED
-- in the follow-up tranche below; `shortExact_godementCanonicalObj`, hard —
-- statement withdrawn from compiled code per the 2026-11-19 coordinator
-- arbitration on #25661 (mothers #25599/#25605 require 0 → 0), kept as a
-- documented comment for verbatim resurrection; the module holds zero
-- remaining proof holes and the lake's sorry baseline stays 0).
--
-- **Follow-up tranche**: the degree-0 case of the easy target is PROVED
-- (`godementCanonicalMap_comp_zero_zero` — `C⁰` of a null composite via
-- `godementMapHom_comp`); the two-time recursion is named
-- (`godementCanonicalMap_one`, shape `μ` at degree 1;
-- `godementCanonicalMap_succ_two`, shape `dⁿ` at degrees ≥ 2; carrier
-- `godementCokernelMap`); and the **generic successor link is PROVED,
-- hypothesis-free** (`godementCokernelMap_comp`): the earlier diagnosis
-- (domain-side vs codomain-side verticals, `cokernel.map_zero` route) is
-- RESORBED — killing by domain-side vertical was the wrong route, not a
-- missing hypothesis. The working route is `cancel_epi` along `cokernel.π`
-- (an epimorphism by construction of the cokernel, no assumption), the two
-- transport squares `e₁ e₂` being `cokernel.π_desc` at the
-- definitionally-unfolded successor arrow (`godementDChainMap_succ_left`:
-- the right vertical of the degree-`n` square IS the left vertical — i.e.
-- the stage arrow — of the degree-`n + 1` one). The induction runs
-- `P (n+1) → Q n → P (n+2)` for every `n ≥ 0` without any hypothesis,
-- covering all degrees ≥ 2.
--
-- **The rank-1 base case is CLOSED, also hypothesis-free — and it does NOT
-- go through the snake.** `P 1` reduces (`godementCanonicalMap_one` on both
-- factors, then `← godementMapHom_comp`) to the nullity of the composite of
-- the two unit-cokernel arrows `c₁μ ≫ c₂μ`, and that nullity is
-- **computational** (`godementCokernelMap_comp_rank_one`): the canonical
-- projection of the unit cokernel transports each cokernel arrow into the
-- right vertical of the unit square (`cokernel.π_desc`), giving
-- `π₁ ≫ c₁μ ≫ c₂μ = C⁰(S.f) ≫ C⁰(S.g) ≫ π₃ = C⁰(S.f ≫ S.g) ≫ π₃ = C⁰ 0 ≫ π₃ = 0`
-- by `godementMapHom_comp`, `S.zero` and `godementMapHom_zero`; `cancel_epi`
-- on the projection (an epimorphism by construction) concludes. The full
-- induction `n = 0 | 1 | m + 2` (`godementCanonicalMap_comp_zero`) then
-- closes the easy target at **every degree**, with no hypothesis at all.
-- Discarded routes, for the record: (a) `cokernel.map_zero` read backwards
-- (domain-side vs codomain-side vertical) — a wrong route, not a missing
-- hypothesis; (b) deriving rank 1 from the rank-0 snake connector
-- (`L₃_exact` of `SnakeInput`) — needless: the snake remains the organ of
-- the **hard** target (mono/epi of the stages and annihilation of the
-- connector `δ` by `hsep`/`hres`), not of the nullity of the composite.
--
-- **Part 101 landed in the FR twin**: the short exactness of
-- `C⁰`, categorified and stalkwise. `Grothendieck.shortExact_godementMapHom`
-- — the SES of `C⁰`-images as a short exact sequence **in the presheaf
-- category** itself: Part 98 had it open by open, and the evaluation
-- functors preserve finite limits and colimits while jointly reflecting
-- isomorphisms, so `JointlyReflectIsomorphisms.shortExact_iff` transports
-- the pointwise statement to the categorical one.
-- `Grothendieck.shortExact_stalk_godementMapHom` — the stalk version, by
-- exactness of the stalk functor (`exact_tfae`).
-- `Grothendieck.shortExact_stalk_godementCanonicalMap_zero` — the
-- degree-`0` row of the canonical complexes, read at every stalk, is short
-- exact: the `n = 0` base of the degreewise SES (`godementCanonicalMap_zero`
-- is `rfl`, the degree-0 row **is** the row of `C⁰`-images). **Not posed** —
-- the named frontier: degrees `n + 1` of the degreewise SES (snake lemma at
-- the stalks, vanishing of the connecting morphism via
-- `isZero_stalk_homology_godementCanonicalComplex`, Part 93(b)), then the
-- assembly `shortExact_iff_degreewise_shortExact` towards the SES of
-- canonical complexes.

-- **Part 103 — the degree-0 tranche of the hard target is PROVED and
-- COMPILED**: `shortExact_godementCanonicalObj_zero` — the stage SES at step
-- `0`, in the exact shape of the withdrawn statement. At step `0` the stage
-- is `C⁰` of the term (`godementCanonicalObj_zero`) and the stage arrow is
-- `C⁰` of the short-complex arrow (`godementCanonicalMap_zero`), so the
-- step-0 stage SES is the `C⁰`-image of the SES `S` — that is
-- `shortExact_map_godementFunctor` (Part 99, rank 0), whose `exact` field is
-- transported to the shape of the withdrawn statement; the mono comes from
-- Part 86 (`godementMapHom_mono`), the epi from Part 98
-- (`epi_godementMapHom_of_epi`).
--
-- What the tranche leaves open — and that is the substance: the steps
-- `n ≥ 1`. There the stage is `C⁰(coker dⁿ)` and the stage arrow is `C⁰` of
-- the cokernel arrow (`godementCanonicalMap_succ_two`): the stage SES
-- requires the cokernel SES
-- `0 → coker dⁿ_{X₁} → coker dⁿ_{X₂} → coker dⁿ_{X₃} → 0`, hence (a) the
-- annihilation of the connector `δ` by the snake lemma (`SnakeInput`) —
-- `hsep` killing `ker μ_{X₃}` at the priming step, `hres` killing `ker dⁿ`
-- at the following ones — and (b) the monicity of the cokernel arrows,
-- which goes through `mono_cokernel_map_of_isPullback`: the unit square must
-- be a pullback. `hsep` bears on the **right** term only; the separatedness
-- of the left term is a hypothesis to be established (or added to the
-- statement) before even step `1`. **Part 104 below REFUTES that last
-- sentence**: the separatedness of the left term is not required.
--
-- **Part 107 below CLOSES step `1`**: `shortExact_godementCanonicalObj_one` —
-- the stage SES at step `1`, in the exact shape of the withdrawn statement,
-- under `S.ShortExact` and `Mono (toGodement S.X₃)` only, and **without** the
-- hypothesis `hres`, which does not enter at this step: monicity through the
-- cartesian square of the units (Part 106), epimorphism and median exactness
-- through Mathlib's snake lemma on the diagram of the units. The steps `n ≥ 2`
-- remain open, where the connector `δ` is to be killed by the exactness of the
-- resolution of the right term (`hres`).
--
-- **Part 108 below CLOSES ALL steps**: `shortExact_godementCanonicalObj` — the
-- stage SES at every degree `n`, in the verbatim conclusion of the withdrawn
-- statement, under `S.ShortExact` and `Mono (toGodement S.X₃)` only, and
-- **without** `hres`, which is superfluous: the exactness of the resolution of
-- the right term is only needed at the stalks, where it is unconditional.

/-!
### Part 104 — the units square is a pullback: the separatedness of the LEFT
term is NOT required

Part 103 delivered step `n = 0` of `shortExact_godementCanonicalObj` and named
the frontier of step `1`: the separatedness of the **left** term (`X₁`) looked
required — Part 103 writes it: "`hsep` bears on the **right** term only; the
separatedness of the left term is a hypothesis to be established (or added to
the statement) before even step `1`".

**It is not.** The lemma below shows that the units square

    X₁ ──f──▶ X₂        C⁰X₁ ──C⁰f──▶ C⁰X₂
    │         │          │            │
   μ₁        μ₂         μ₁           μ₂

is a **pullback** as soon as the **right** term is separated (`Mono (toGodement
S.X₃)`) and the sequence `0 → X₁ → X₂ → X₃ → 0` is short exact: the fibre of
the square is **bijective** — existence by `godementUnits_pullback`,
uniqueness by `godementUnits_pullback_unique`. This is the brick that unlocks
step `1`: the `IsPullback` shape of the same square, obtained through
`mono_cokernel_map_of_isPullback`, will give the monicity of the cokernel
arrow `coker μ₁ → coker μ₂` **without any hypothesis on `X₁`**.

The argument is **local** and mobilizes nothing but stalk facts:

1. `C⁰f(z) = μ₂(y)` gives componentwise `fₓ(z x) = germ_x(y)`;
2. composing by `gₓ` and using `g ∘ f = 0`, the germs of `g(y)` vanish — hence
   `g(y) = 0`, by **injectivity of the unit of `X₃`** (this is the only
   separatedness used, and it bears on the right term);
3. exactness `ker g = im f` then gives `x₀ ∈ X₁(U)` with `f(x₀) = y`;
4. `fₓ` injective (the mono of `S.f` transported to the stalk by AB5) gives
   `germ_x(x₀) = z x`;
5. **uniqueness** requires only the monicity of `f`: two sections of `X₁` over
   `U` with the same image by `f` are equal.

No passage through the snake lemma is required at this level: the rigidity of
the stalk products (`C⁰F(U) = ∏_{x ∈ U} Fₓ`) suffices.
-/

/-!
### Part 105 — the fibre of the units square is compatible with restriction

Part 104 established that the fibre of the units square is **bijective** —
existence by `godementUnits_pullback`, uniqueness by
`godementUnits_pullback_unique`. But a pointwise bijection is not yet a
**global** construction: to state the `IsPullback` shape of the units square —
and draw from it the monicity of the cokernel arrow `coker μ₁ → coker μ₂`
through `mono_cokernel_map_of_isPullback` — the fibres must **glue** into a
morphism of presheaves, that is, the fibre bijection must **respect
restriction**.

This is what Part 105 proves:

1. **Preservation** (`godementUnits_pullback_res`): if `x` is a fibre element
   over `V` (that is, `f(x) = y` and `unit(x) = z`), then the restriction of
   `x` to `U ⊆ V` is again a fibre element over `U`: **both** fibre equations
   are carried over. The first comes from the **naturality** of `S.f` (a
   morphism of presheaves commutes with restriction); the second from the fact
   that **the germ commutes with restriction**
   (`TopCat.Presheaf.germ_res_apply`).
2. **Restricted uniqueness** (`godementUnits_pullback_res_unique`): the fibre
   element over `U` is not *a* fibre element, it is **the** restriction of the
   one over `V` — Part 104's uniqueness applied at `U` identifies any section
   of `X₁` whose image by `f` is `S.X₂.map i.op y` with the restriction of `x`.

The first lemma uses **no short-exactness hypothesis** at all: it is a fact of
naturality. The second uses one (Part 104's uniqueness depends on it), but
**none** on `X₁`: the separatedness of the left term stays unused, as in Part
102.

What is still missing, and what Part 105 does not do: the **existence** half of
the gluing — making sure that the restricted datum `(y', z')` does have, at the
level of `U`, the shape Part 104 consumes (a Godement section of `C⁰X₁(U)`),
so that the restricted uniqueness can be applied to an element that
**exists**. Part 105 supplies the **uniqueness** half; the open question is a
**descent on stalks**, not an algebraic difficulty.
-/

/-!
### Part 106 — the units square is cartesian: the degree `1` stage arrow is a
monomorphism

Part 104 established the **fibre bijection** of the units square open by open,
and Part 105 its compatibility with restriction. What was missing was the
passage to the **global cartesian square** in the category of presheaves. Part
106 provides it through the joint reflection of limits by the evaluation
functors (`evaluationJointlyReflectsLimits`): a square of presheaves is a
pullback as soon as each of its components, open by open, is one. The
composition of the pointwise lifts into a morphism of presheaves is therefore
not to be constructed by hand — joint reflection produces it, and the
compatibility with restriction of Part 105 is not required for this step.

The pointwise ingredient is Part 104, nothing more: at a fixed `U`, every
section `z` of `C⁰X₁(U)` whose image by `C⁰f` is the unit of a section `y` of
`X₂(U)` lifts **uniquely** to a section `x` of `X₁(U)`. The additivity of the
lift — which Part 104 does not state — follows from that uniqueness: `x + x'`
and the lift of `y + y'` have the same image by `f`, hence are equal.

Consequence, and the purpose of this tranche: the stage arrow at degree `1`,
`godementCanonicalMap S.X₁ S.X₂ S.f 1 = C⁰(coker μ₁ → coker μ₂)`, is a
monomorphism (`mono_godementCanonicalMap_one`) — the **mono** half of the SES
of the stages at rank `1`. It is obtained through
`Abelian.mono_cokernel_map_of_isPullback` (`CategoryTheory/Abelian/CommSq.lean`)
applied to the units square, then through the preservation of monomorphisms by
`C⁰` (`godementMapHom_mono`). The **epi** half at the same rank (`Epi` of the
arrow `C⁰(coker μ₂) → C⁰(coker μ₃)`) and the median exactness of the stage
complex remain the named frontier: both read on the six-term sequence of the
snake lemma (`SnakeInput.snake_lemma` : `ker μ₁ → ker μ₂ → ker μ₃ → coker μ₁ →
coker μ₂ → coker μ₃`), whose instance on the diagram of the units is not built
here. Under `hsep`, `ker μ₃` is zero — the connecting map vanishes, and the
injectivity of `coker μ₁ → coker μ₂` is obtained here along the cartesian
square, without the snake.

**Stacks reference** — *absent*: no named statement at Stacks says that the
square of the units `f_* f^*` is cartesian; the closest counterpart,
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`, is the
Godement unit, with no cartesian-square property — and, on the presheaf side,
`Cohomology/CechDerivedEffaceability/GodementResolution.lean:204`
`mono_godUnit` only says that the unit is mono. The square of the units is a
pullback — open by open, then globally.
-/

/-!
### Part 107 — the short exact sequence of the stages at rank `1`

Part 106 delivered the **mono** half of the sequence of the stages at rank `1`:
the arrow `C⁰(coker μ₁ → coker μ₂)` is a monomorphism, by the cartesian square
of the units. The **epi** half (`C⁰(coker μ₂ → coker μ₃)`) and the median
exactness were missing. This part establishes them and closes rank `1`: the
sequence `0 → C¹X₁ → C¹X₂ → C¹X₃ → 0` is short exact.

**The organ is Mathlib's snake lemma** (`ShortComplex.SnakeInput`,
`Algebra/Homology/ShortComplex/SnakeLemma.lean:64`), on the diagram of the
units: the row `L₁` is the short exact sequence `S`, the row `L₂` its image by
`C⁰`, and the vertical arrow `v₁₂` carries the three units `μ₁`, `μ₂`, `μ₃`.
The cokernel row `L₃` is `0 → coker μ₁ → coker μ₂ → coker μ₃ → 0` — exactly the
cokernel arrows of Part 106 — and the snake gives it **exact** (`L₃_exact`, same
file, line 222) with last arrow **epi** (`epi_L₃_g`, line 204). The monicity of
the first arrow is not asked of the snake: it is that of Part 106, obtained by
the cartesian square, under the sole separatedness of the right term.

The instance follows that of `snakeInput` in
`CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean:144`: the kernel
and the cokernel of a morphism of short complexes are read term by term
(`ShortComplex.isLimitOfIsLimitπ` and `isColimitOfIsColimitπ`,
`Algebra/Homology/ShortComplex/Limits.lean:36` and `:169`).

The transport by `C⁰` is that of rank `0` (`shortExact_map_godementFunctor`):
componentwise exactness (`exact_app_godementMapHom`), mono by
`godementMapHom_mono`, epi by `epi_godementMapHom_of_epi`. The stage arrow at
rank `1` being, by definition, `C⁰` of the cokernel arrow
(`godementCanonicalMap_one`), the sequence of the stages at rank `1` is the
image by `C⁰` of the sequence of the cokernels of the units
(`map_godementFunctor_cokernelMapUnits`).

**Stacks reference** — *partial*: the sequence of the stages at rank `1` is the
lake's (the image by `C⁰` of a short exact sequence has no named statement at
Stacks); its cokernel-sequence half is Tag 010H, whose generic form the Lean code of
Stacks gives (`shortExact_cokernelShortComplex`, `AxiomMath/Stacks` commit
`0fda2261`) — the lake's organ, Mathlib's snake lemma, is registered there as that
same Tag 010H.

Still to be named: the ranks `n ≥ 2` — **closed by Part 108 below** — and the
assembly into a long exact sequence.
-/

/-!
### Part 108 — the hard target: the sequence of the stages is short exact at every degree

Parts 103 and 107 delivered steps `n = 0` and `n = 1` of
`shortExact_godementCanonicalObj`. This part delivers **all steps**, and lifts
along the way the hypothesis `hres` of the original statement: the exactness of
the canonical resolution of the right term is only required **at the stalks**,
where it is unconditional (`stalk_exact_godementCanonicalD`,
`stalk_exact_toGodement_godementCanonicalDZero`). The architecture is not the
one sketched in Part 100 (a `SnakeInput` instance on the stage SES's and the
killing of the connecting map `δ` by `hres`) but a stalk route:

1. a generic chase in `AddCommGrpCat` (`shortExact_of_cokernelData_of_lift`)
   gives the short exactness of the cokernels under **lifting of the cocycles**;
2. at the stalk, this lifting comes from the exactness of the resolution of the
   right term and from the epimorphism of the **previous** stage
   (`shortExact_stalk_cokernelMap_godementCanonicalD`);
3. `C⁰` sees only the stalks: a stalkwise short exact sequence becomes a short
   exact sequence of presheaves (`shortExact_map_godementFunctor_of_stalk`);
4. the sequence of the stages at degree `n + 2` is the image by `C⁰` of the
   sequence of the cokernels of the differentials at degree `n`
   (`map_godementFunctor_cokernelMap`), and strong induction supplies the three
   required stages.

**Stacks reference** — *partial*: the degreewise exactness of the canonical
Godement complex [God58, Chap. II §4.1] has no named statement at Stacks; the
cokernel-sequence half is Tag 010H (`shortExact_cokernelShortComplex`), and the
preservation by `C⁰` is the stalkwise lemma above. Stacks gets the exactness of
the complex of a **single** sheaf by homotopy on the stalks
(`StalkHomotopy.lean:520/558`), not the degreewise exactness of the stages of a
short exact sequence.
-/

end Grothendieck_en
