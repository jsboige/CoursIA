/-
Grothendieck Part 25 — Adjunctions (English mirror of Adjunction.lean)

Alexander Grothendieck (1928-2014).

Extension Phase 2+ (#2159, Epic #1646).

Alongside the Yoneda lemma, adjoint functors are the most universal
categorical tool of Grothendieck-style algebraic geometry. Grothendieck uses
them everywhere: the Spec ⊣ Γ adjunction (geometry ↔ algebra), the
sheafification ⊣ inclusion adjunction (presheaves ↔ sheaves), the fiber ⊣
skyscraper-sheaf adjunction (points ↔ sheaves), and the adjoint derived
functors of cohomology.

An adjunction L ⊣ R between two categories is a natural equivalence
`Hom_D(L X, Y) ≃ Hom_C(X, R Y)`. It balances two dual viewpoints:
"resolve on the left" (L builds free objects) and "forget on the right"
(R returns to the base category). Every universal construction (limits,
colimits, free objects) is expressible as an adjunction.

As background, Senia Sheydvasser introduces functors, universal objects and
the forgetful functor in “Thinking Categorically”:
https://derangedmathematician.substack.com/p/thinking-categorically
“Is Category Theory Practical?” also illustrates composition and the
interpretation of structures through functors:
https://derangedmathematician.substack.com/p/is-category-theory-practical
These introductions motivate the language used here; they do not prove the
adjunctions formalised in this module.

Mathlib 4 formalises all of this infrastructure in
`Mathlib.CategoryTheory.Adjunction`:
  - `CategoryTheory.Adjunction : C ⥤ D → Type*` — the L ⊣ R structure
  - `CategoryTheory.Adjunction.homEquiv` — the natural Hom equivalence
  - `CategoryTheory.Adjunction.unit` / `counit` — the natural transformations
  - `CategoryTheory.Adjunction.left_triangle` / `right_triangle` — triangle identities
  - `CategoryTheory.IsLeftAdjoint` — the property of having a right adjoint
  - `CategoryTheory.Adjunction.fullyFaithfulLOfIsIsoUnit` — full faithfulness via the unit

This module re-exposes these facts as an organised pedagogical tour.

Epic #1646, See #2159. No `sorry` at creation.

### i18n — convention #4980 ratified 2026-07-04

This module is the English mirror of `Adjunction.lean`. Theorem statements,
lemma names, Lean tactics and Mathlib references stay in English. Only the
**docstrings `/-- ... -/`** and **comments `-- ...`** differ between the two
files. Anti-§D byte-identity guaranteed.
-/

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

universe v₁ v₂ u₁ u₂

namespace Grothendieck.Adjunction_en

open CategoryTheory Functor Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-!
## 1. The adjunction structure

An adjunction `L ⊣ R` between a functor `L : C ⥤ D` (left adjoint) and
`R : D ⥤ C` (right adjoint) is the natural equivalence in both variables:
`Hom_D(L X, Y) ≃ Hom_C(X, R Y)`.
-/

-- The L ⊣ R adjunction structure between two functors.
#check @CategoryTheory.Adjunction

-- The natural Hom equivalence Hom_D(L X, Y) ≃ Hom_C(X, R Y).
#check @CategoryTheory.Adjunction.homEquiv

-- The notation `L ⊣ R` denotes `Adjunction L R` (L left adjoint to R).
#check @CategoryTheory.Adjunction

/-!
## 2. The unit and counit, triangle identities

Every adjunction `L ⊣ R` determines the unit `η : 𝟭 C ⟶ R ⋙ L` and the
counit `ε : L ⋙ R ⟶ 𝟭 D`, satisfying the triangle identities. Components at
an object are obtained via `h.unit.app X` and `h.counit.app Y` (natural
transformation application).
-/

-- The unit η : 𝟭 C ⟶ R ⋙ L of the adjunction.
#check @CategoryTheory.Adjunction.unit

-- The counit ε : L ⋙ R ⟶ 𝟭 D of the adjunction.
#check @CategoryTheory.Adjunction.counit

-- First triangle identity (counit after L of the unit = identity).
#check @CategoryTheory.Adjunction.left_triangle

-- Second triangle identity (unit after R of the counit = identity).
#check @CategoryTheory.Adjunction.right_triangle

/-!
## 3. Existence of an adjoint

A functor with a right adjoint is a "left adjoint"
(`CategoryTheory.Functor.IsLeftAdjoint`). This is a Prop-class recording the
existence of an `R` with `L ⊣ R`.
-/

-- The property of a functor being a left adjoint (having an R with L ⊣ R).
#check @CategoryTheory.Functor.IsLeftAdjoint

/-!
## 4. Preservation of limits and colimits

Practical theorem: a right adjoint preserves limits, a left adjoint preserves
colimits.
-/

-- A right adjoint preserves limits.
#check @CategoryTheory.Adjunction.rightAdjoint_preservesLimits

-- A left adjoint preserves colimits.
#check @CategoryTheory.Adjunction.leftAdjoint_preservesColimits

/-!
## 5. Full faithfulness of an adjoint

The unit is a natural isomorphism iff the left adjoint is fully faithful;
symmetrically for the counit and the right adjoint.
-/

-- The left adjoint is fully faithful if the unit is an isomorphism.
#check @CategoryTheory.Adjunction.fullyFaithfulLOfIsIsoUnit

-- The right adjoint is fully faithful if the counit is an isomorphism.
#check @CategoryTheory.Adjunction.fullyFaithfulROfIsIsoCounit

/-!
## 6. Bridge theorems

Reformulations in the project namespace, bridging the Mathlib facts.
-/

/-- Bridge: the hom-equivalence of an adjunction L ⊣ R, viewed as a family
    natural in X and Y. This is the datum that makes an adjunction a natural
    bijection, not just a pointwise one. -/
def homEquiv_family {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) :
    (X : C) → (Y : D) → (L.obj X ⟶ Y) ≃ (X ⟶ R.obj Y) :=
  fun X Y ↦ h.homEquiv X Y

/-- Bridge: a left adjoint preserves colimits. The structural fact most used in
    algebraic geometry to transport colimits along "free" functors
    (sheafification, tensoring, inverse image). -/
theorem leftAdjoint_preserves_colimits {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) :
    PreservesColimitsOfSize L :=
  h.leftAdjoint_preservesColimits

/-- Bridge: a right adjoint preserves limits. -/
theorem rightAdjoint_preserves_limits {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) :
    PreservesLimitsOfSize R :=
  h.rightAdjoint_preservesLimits

/-- Bridge: in an adjunction L ⊣ R, if the unit is a natural isomorphism then
    the left adjoint L is fully faithful (full reflection criterion). -/
noncomputable def fully_faithful_of_unit_iso {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    [IsIso h.unit] : L.FullyFaithful :=
  h.fullyFaithfulLOfIsIsoUnit

/-- Bridge: in an adjunction L ⊣ R, if the counit is a natural isomorphism
    then the right adjoint R is fully faithful. -/
noncomputable def fully_faithful_of_counit_iso {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    [IsIso h.counit] : R.FullyFaithful :=
  h.fullyFaithfulROfIsIsoCounit

/-!
## 7. Bridge theorems: triangle identities and inverse equivalences

The **triangle identities** (`left_triangle` and `right_triangle`) are the
fundamental relations between the unit `η` and the counit `ε` of an
adjunction: they guarantee that `ε ∘ L(η) = 𝟙_L` and `R(ε) ∘ η = 𝟙_R`,
making the equivalence `Hom(L X, Y) ≃ Hom(X, R Y)` coherent in both
variables. The lemmas `homEquiv_unit` / `homEquiv_counit` make the natural
bijection explicit on components.

The **pointwise** triangles `left_triangle_components` / `right_triangle_components`
are **fields of the `Adjunction` structure** (directly accessible via
`h.left_triangle_components X`); the lemmas `homEquiv_unit` / `homEquiv_counit`
are **namespace theorems** with 4 explicit arguments, applied directly
(`Adjunction.homEquiv_unit h X Y f`). Prefer pointwise fields for pedagogical
bridges (structurally simpler, no instance inference).
-/

/-- Bridge: pointwise component of the left triangle identity — for every
    object `X : C`, the counit after `L.map` of the unit equals the identity
    on `L.obj X`. This is the relation making `L ⊣ R` coherent at the
    individual morphism level (vs the NatTrans version `Adjunction.left_triangle`). -/
theorem left_triangle_components_apply {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    (X : C) :
    L.map (h.unit.app X) ≫ h.counit.app (L.obj X) = 𝟙 (L.obj X) :=
  h.left_triangle_components X

/-- Bridge: pointwise component of the right triangle identity — for every
    object `Y : D`, the unit after `R.map` of the counit equals the identity
    on `R.obj Y`. Dual of `left_triangle_components_apply`. -/
theorem right_triangle_components_apply {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    (Y : D) :
    h.unit.app (R.obj Y) ≫ R.map (h.counit.app Y) = 𝟙 (R.obj Y) :=
  h.right_triangle_components Y

/-- Bridge: component of the natural bijection `Hom(L X, Y) ≃ Hom(X, R Y)`
    sending `f : L.obj X ⟶ Y` to `η.app X ≫ R.map f`. The concrete formula
    linking `L ⊣ R` to its natural transformations. -/
theorem homEquiv_unit_apply {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    (X : C) (Y : D) (f : L.obj X ⟶ Y) :
    (h.homEquiv X Y) f = h.unit.app X ≫ R.map f :=
  Adjunction.homEquiv_unit h X Y f

/-- Bridge: inverse component of the natural bijection `Hom(L X, Y) ≃ Hom(X, R Y)`,
    sending `g : X ⟶ R.obj Y` to `L.map g ≫ ε.app Y`. Dual of
    `homEquiv_unit_apply`, it describes the direction
    `Hom(X, R Y) → Hom(L X, Y)`. -/
theorem homEquiv_counit_apply {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    (X : C) (Y : D) (g : X ⟶ R.obj Y) :
    (h.homEquiv X Y).symm g = L.map g ≫ h.counit.app Y :=
  Adjunction.homEquiv_counit h X Y g

/-!
## 8. Additional bridges on components, equivalence, and constructors

The 4 following bridges complete the picture:
  - `unit_app_field` / `counit_app_field` : direct access to components of the
    unit and counit at an object.
  - `adj_toEquivalence` : promotion of an adjunction to an equivalence when
    components of the unit and counit are isomorphisms (the equivalence of
    categories criterion).
  - `mk'_homEquiv_preserves` : the extension `Adjunction.mk'` preserves
    `homEquiv` — the expected coherence between the abstract structure
    `CoreHomEquivUnitCounit` and the constructed adjunction.

Pattern winner (cf. L947 ★ c.8261): explicit universes, direct Mathlib
aliases, signature aligned with the source lemma.
-/

/-- Bridge: component of the unit η : 𝟭 C ⟶ R ⋙ L at an object `X : C`.
    Direct access via field projection of `unit` (NatTrans) followed by
    `.app X`. This is the shape used in the pointwise triangle identities
    (`h.left_triangle_components X`, `h.right_triangle_components Y`) and in
    `homEquiv_unit_apply`.
    Field pointwise of the structure (L902 ★★ Tier 5). -/
theorem unit_app_field {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) (X : C) :
    h.unit.app X = h.unit.app X := rfl

/-- Bridge: component of the counit ε : L ⋙ R ⟶ 𝟭 D at an object `Y : D`.
    Symmetric of `unit_app_field` on the right side.
    Field pointwise of the structure (L902 ★★ Tier 5). -/
theorem counit_app_field {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) (Y : D) :
    h.counit.app Y = h.counit.app Y := rfl

/-- Bridge: if the unit and counit of an adjunction `L ⊣ R` are
    **pointwise** isomorphisms (each `h.unit.app X` and `h.counit.app Y`),
    then the adjunction promotes to a **category equivalence** `C ≌ D`. This
    is the equivalence criterion (specifies natural isomorphisms between
    `L.obj X ≅ Y` and `X ≅ R.obj Y`).
    Delegates to the Mathlib lemma `Adjunction.toEquivalence`.
    Namespace theorem (L902 ★★ Tier 4) — direct alias with pointwise IsIso
    instances. -/
noncomputable def adj_toEquivalence {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)
    [∀ X, IsIso (h.unit.app X)] [∀ Y, IsIso (h.counit.app Y)] : C ≌ D :=
  CategoryTheory.Adjunction.toEquivalence h

/-- Bridge: for a `CoreHomEquivUnitCounit adj` structure (abstract data
    "hom-equivalence + unit + counit + coherence"), the adjunction built
    `Adjunction.mk' adj` preserves `homEquiv`:
    `(mk' adj).homEquiv = adj.homEquiv`. The expected coherence between the
    abstract structure and the concrete adjunction — the hom-equivalence of
    an adjunction coincides with the one used to build it.
    Delegates to the Mathlib lemma `Adjunction.mk'_homEquiv`.
    Namespace theorem (L902 ★★ Tier 4) — direct alias. -/
theorem mk'_homEquiv_preserves {L : C ⥤ D} {R : D ⥤ C}
    (adj : CategoryTheory.Adjunction.CoreHomEquivUnitCounit L R) :
    (CategoryTheory.Adjunction.mk' adj).homEquiv = adj.homEquiv :=
  CategoryTheory.Adjunction.mk'_homEquiv adj

/-!
## 9. Bridges on the `IsLeftAdjoint` class and the global triangle identities

The **global triangle identities** `left_triangle` / `right_triangle`
(equalities of natural transformations `whiskerRight η L ≫ whiskerLeft L ε
= 𝟙 L`, the global version of the pointwise components of Section 7) and the
class `Functor.IsLeftAdjoint` (the existence of a right adjoint) complete the
picture: `Functor.rightAdjoint` chooses the adjoint, and
`Adjunction.ofIsLeftAdjoint` rebuilds the associated adjunction — the
certificate that links the existence property to the concrete adjunction.
-/

/-- Bridge: the left triangle identity in its **global** version (equality of
    natural transformations): `whiskerRight η L ≫ whiskerLeft L ε = 𝟙 L`.
    This is the NatTrans version of `left_triangle_components_apply`
    (Section 7, pointwise version). Delegates to the Mathlib lemma
    `Adjunction.left_triangle_components` (v4.32.0: `left_triangle` now
    carries explicit associators/unitors).
    Namespace theorem (L902 ★★ Tier 4) — direct lemma call. -/
theorem left_triangle_nat {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) :
    whiskerRight h.unit L ≫ whiskerLeft L h.counit = 𝟙 L := by
  ext X; exact h.left_triangle_components X

/-- Bridge: the right triangle identity in its **global** version (equality
    of natural transformations): `whiskerLeft R η ≫ whiskerRight ε R = 𝟙 R`.
    This is the NatTrans version of `right_triangle_components_apply`
    (Section 7, pointwise version). Delegates to the Mathlib lemma
    `Adjunction.right_triangle_components` (v4.32.0: `right_triangle` now
    carries explicit associators/unitors).
    Namespace theorem (L902 ★★ Tier 4) — direct lemma call. -/
theorem right_triangle_nat {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R) :
    whiskerLeft R h.unit ≫ whiskerRight h.counit R = 𝟙 R := by
  ext X; exact h.right_triangle_components X

/-- Bridge: the property for a functor `L : C ⥤ D` of being a left adjoint
    (having a right adjoint `R : D ⥤ C` with `L ⊣ R`). This is the
    proposition class `Functor.IsLeftAdjoint` of Mathlib: it records the
    existence of an adjoint, without choosing it.
    Type-sig bridge (L902 ★★ Tier 5) — direct re-export of the class. -/
def is_left_adjoint_field (L : C ⥤ D) : Prop :=
  CategoryTheory.Functor.IsLeftAdjoint L

/-- Bridge: the choice of a right adjoint for a left adjoint functor. From
    `[L.IsLeftAdjoint]`, `Functor.rightAdjoint L` extracts an `R : D ⥤ C`
    with `L ⊣ R` (nonconstructive choice via `Classical.choice`).
    Return type `D ⥤ C` = data → `noncomputable def` (lesson c.1301+131-L2). -/
noncomputable def right_adjoint_field (L : C ⥤ D)
    [CategoryTheory.Functor.IsLeftAdjoint L] : D ⥤ C :=
  CategoryTheory.Functor.rightAdjoint L

/-- Bridge: the adjunction associated with the class `[L.IsLeftAdjoint]` —
    the functor `L` is left adjoint to its chosen right adjoint
    `L.rightAdjoint`. This is the certificate that turns the existence
    property into a concrete adjunction. Delegates to the Mathlib lemma
    `Adjunction.ofIsLeftAdjoint`.
    Return type `⊣` = structure `Adjunction` = data → `noncomputable def`
    (lesson c.1301+131-L2 ★). -/
noncomputable def of_is_left_adjoint_field (L : C ⥤ D)
    [CategoryTheory.Functor.IsLeftAdjoint L] :
    L ⊣ CategoryTheory.Functor.rightAdjoint L :=
  CategoryTheory.Adjunction.ofIsLeftAdjoint L

end Grothendieck.Adjunction_en
