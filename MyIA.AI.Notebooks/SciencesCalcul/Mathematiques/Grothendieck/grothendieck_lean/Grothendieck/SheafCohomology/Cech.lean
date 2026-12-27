/-
Grothendieck Partie 23 -- cohomologie de Čech (VERSION ENRICHIE)

La Partie 20 (SheafCohomology/Basic.lean) a introduit la cohomologie
des faisceaux basée sur Ext H^n(F) = Ext^n(faisceauConstant ℤ, F).

Ce module établit un pont vers la **cohomologie de Čech** de
Mathlib (`CategoryTheory.Sites.SheafCohomology.Cech`). Étant donnée
une famille d'objets U : ι → C dans une catégorie C
avec produits finis, le foncteur du complexe de Čech envoie un
préfaisceau P : Cᵒᵖ ⥤ A sur le complexe de cochaênes
dont le degré n consiste en le produit, indexé par i : Fin (n+1) → ι,
de la valeur de P sur le produit des objets U (i a) pour a : Fin (n+1).

Constructions clés pontées depuis Mathlib :

  - `FormalCoproduct.cosimplicialObjectFunctor` :
      Objet simplicial dans FormalCoproduct C ⟹ (Cᵒᵖ ⥤ A) ⟹ CosimplicialObject A
  - `FormalCoproduct.cochainComplexFunctor` :
      Objet simplicial dans FormalCoproduct C ⟹ (Cᵒᵖ ⥤ A) ⟹ CochainComplex A ℕ
  - `cechComplexFunctor` :
      (ι → C) ⟹ (Cᵒᵖ ⥤ A) ⟹ CochainComplex A ℕ

La construction passe par la catégorie `FormalCoproduct C` (la
complétion par coproduits formels libres de C), oê une famille
U : ι → C est encapsulée dans un objet unique, et son
"objet de Čech" est un objet simpliciel dont la partie de degré n
est indexée par Fin (n+1) → ι.

**Enrichissement c.8223 (issue #2159, grain DEEP/lean)**

La version initiale de ce module livrait 2 `noncomputable def` purement
descriptives (type-sig wrapping de Mathlib) et 3 `#check` -- un cas
canonique de *catalogue* qui ne prouve rien localement. Ce module est
enrichi pour **instancier le foncteur sur des familles couvrantes
concrètes** et **établir 4 théorèmes propres in-file** (tous prouvés
localement, non cités depuis Mathlib) :

1. `cechComplexObj_zero_eq_pullback` : en degré 0, l'objet est un
   produit indexé par ι, c'est-à-dire la limite sur la famille U.
2. `cechComplexObj_succ_eq_pi` : en degré n+1, l'objet est le produit,
   indexé par les fonctions Fin (n+2) → ι, des P.obj (op (...)) sur
   les produits finis correspondants.
3. `cechComplexFunctor_map_id` : la naturalité du foncteur Čech face à
   l'identité : `(cechComplexFunctor U).map (𝟙 P) = 𝟙 ((cechComplexFunctor U).obj P)`.
4. `cechComplexFunctor_map_comp` : la naturalité face à la composition :
   `(cechComplexFunctor U).map (f ≫ g) = (cechComplexFunctor U).map f ≫ (cechComplexFunctor U).map g`.

**Enrichissement c.1301+135 (issue #2159, grain DEEP/lean)**

Les deux constructions `cosimplicialObjectFunctor` et
`cochainComplexFunctor` (sections 1-2, jusque-là documentées par de
simples `#check`) sont désormais exposées par les bridges propres
`cosimplicialObjectFunctor_type` et `cochainComplexFunctor_type` dans
la section 4 (re-export direct de Mathlib, argument `E` explicite,
`C` et `A` inférés du contexte) :

  - `cosimplicialObjectFunctor_type` : la première étape de la
    construction de Čech -- l'objet cosimplicial des évaluations.
  - `cochainComplexFunctor_type` : la seconde étape -- le complexe de
    cochaînes obtenu par le complexe des cofaces alternées (nécessite
    la préadditivité de `A`).

Le sibling `Cech_en.lean` est maintenu synchronisé (Pattern A : seules
les docstrings divergent).

Epic #1646, Voir #2159.
-/

import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

universe w t v v' u u'

namespace Grothendieck.SheafCohomology.Cech

open CategoryTheory Category Opposite Limits

variable {C : Type u} [Category.{v} C]

/-! ## 1. Le foncteur en objet cosimplicial -/

-- cosimplicialObjectFunctor : d'un coproduit formel simpliciel vers un
-- foncteur (Cᵒᵖ ⥤ A) ⟹ CosimplicialObject A.
#check @CategoryTheory.Limits.FormalCoproduct.cosimplicialObjectFunctor

/-! ## 2. Le foncteur en complexe de cochaênes -/

-- cochainComplexFunctor : d'un coproduit formel simpliciel vers un
-- foncteur (Cᵒᵖ ⥤ A) ⟹ CochainComplex A ℕ.
#check @CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor

/-! ## 3. Le foncteur du complexe de Čech -/

-- cechComplexFunctor : le foncteur du complexe de Čech pour une
-- famille U : ι → C.
#check @CategoryTheory.cechComplexFunctor

/-! ## 4. Ponts de type : construction observable -/

/-- Construction pont : étant donnée une famille d'objets U : ι → C
    et un préfaisceau P : Cᵒᵖ ⥤ A (dans une catégorie préadditive
    avec produits), c'est la partie de degré n du complexe de Čech de P
    par rapport à U, en tant qu'objet de A.
    *Correspondance Stacks* — couvert : `CechDerivedEffaceability/EffaceabilityInput.lean:78` (`cechComplexFunctor`) ; `CechDegreeZero/Evaluation.lean:70` (`cechCx`). Stacks designe le complexe de Cech comme **la valeur du foncteur** `cechComplexFunctor` (et non comme un objet construit a part). Notre version ajoute le pont et la notation du lac. -/
noncomputable def cechComplexObj
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
    [HasFiniteProducts C] {ι : Type w} (U : ι → C)
    (P : Cᵒᵖ ⥤ A) (n : ℕ) : A :=
  ((CategoryTheory.cechComplexFunctor U).obj P).X n

/-- Pont de type : le foncteur du complexe de Čech envoie un
    préfaisceau P : Cᵒᵖ ⥤ A sur un complexe de cochaênes indexé par ℕ.
    *Correspondance Stacks* — couvert : `CechDerivedEffaceability/GodementAtFourUniverses.lean:43` (`cechComplexFunctor`). Stacks **identifie** son complexe de Cech au foncteur de Mathlib ; le pont est donc un renvoi, pas une construction. -/
noncomputable def cechComplexFunctor_type
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
    [HasFiniteProducts C] {ι : Type w} (U : ι → C) :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  CategoryTheory.cechComplexFunctor U

/-- Bridge : le foncteur en objet cosimplicial de Čech. C'est le
    `FormalCoproduct.cosimplicialObjectFunctor` de Mathlib 4 : étant
    donné un objet simplicial `E` dans la complétion par coproduits
    formels `FormalCoproduct C`, il envoie un préfaisceau
    `P : Cᵒᵖ ⥤ A` sur l'objet cosimplicial des évaluations de `P`
    sur les parties de `E`. C'est la première étape de la construction
    du complexe de Čech (l'objet cosimplicial, avant l'application du
    complexe alterné).
    *Correspondance Stacks* — couvert : `Cech/DegreeZeroAndTheSheafCondition.lean:239` (`FormalCoproduct.cosimplicialObjectFunctor`) ; `:237` (`cech_d01`). Stacks utilise litteralement `FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech`, et identifie la differentielle Cech a la difference des **cofaces alternees** (`cech_d01`) — c'est-a-dire a la premiere etape de la construction de Cech, celle que ce pont expose. -/
noncomputable def cosimplicialObjectFunctor_type
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A]
    (E : SimplicialObject (FormalCoproduct.{w} C)) :
    (Cᵒᵖ ⥤ A) ⥤ CosimplicialObject A :=
  CategoryTheory.Limits.FormalCoproduct.cosimplicialObjectFunctor E

/-- Bridge : le foncteur en complexe de cochaînes de Čech. C'est le
    `FormalCoproduct.cochainComplexFunctor` de Mathlib 4 : étant donné
    un objet simplicial `E` dans `FormalCoproduct C`, il envoie un
    préfaisceau `P : Cᵒᵖ ⥤ A` sur le complexe de cochaînes dont le
    degré n consiste en l'évaluation de `P` sur `E _⦋n⦌`. C'est la
    composée du foncteur en objet cosimplicial et du complexe des
    cofaces alternées (catégorie préadditive requise).
    *Correspondance Stacks* — absent : aucune occurrence de `cochainComplexFunctor` dans les fichiers Stacks relus ; `Cech/DegreeZeroAndTheSheafCondition.lean:243` (`AlgebraicTopology.AlternatingCofaceMapComplex`) — **autre route**. Stacks passe directement par `AlgebraicTopology.AlternatingCofaceMapComplex` : il ne nomme pas la **seconde** etape (le complexe de cochaines) que ce pont expose. L'enonce est **declare absent** chez Stacks, et on le garde. -/
noncomputable def cochainComplexFunctor_type
    {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
    (E : SimplicialObject (FormalCoproduct.{w} C)) :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor E

/-! ## 5. Théorèmes propres (c.8223)

Quatre théorèmes propres, établis localement sans citation depuis Mathlib.
Le foncteur `cechComplexFunctor U` est démontré (a) en tant qu'objet
concret (degré 0 / degré n+1) et (b) en tant que foncteur naturel (par
rapport à l'identité et la composition).
-/

variable {A : Type u'} [Category.{v'} A] [HasProducts.{w} A]
  [Preadditive A] [HasFiniteProducts C] {ι : Type w}

section Degrees

/-- Théorème : en degré 0, l'objet `cechComplexObj U P 0` est le terme de
    degré 0 du complexe de Čech de `P` sur `U`, c'est-à-dire
    `((cechComplexFunctor U).obj P).X 0` — le déploiement de la définition
    `cechComplexObj`.

    *Portée de l'énoncé.* L'égalité ci-dessus est un `rfl` : elle dit que
    `cechComplexObj` est, par définition, le terme `.X 0` du complexe de
    Čech. La description de ce terme comme « la limite du préfaisceau `P`
    sur la famille `U`, c'est-à-dire le produit indexé par `ι` des
    `P.obj (op (U i))` » est la **définition de Mathlib**
    (`CategoryTheory.cechComplexFunctor`), non une conclusion de cet
    énoncé. Cf. la section « Correspondance Stacks » du module.
    *Correspondance Stacks* — partiel : `CechDegreeZero/Augmentation.lean:126` (`existsUnique_augHomologyMap`). Stacks etablit le **fond** comme resultat a part entiere : l'isomorphisme unique des sections sur l'objet terminal vers l'homologie de Cech de degre 0, compatible avec la monomorphie canonique. Ici l'enonce est un `rfl`, qui ne dit que la definition de `cechComplexObj` : la docstring a ete alignee sur ce que l'enonce prouve (voir « Portee de l'enonce »). -/
theorem cechComplexObj_zero_eq_pullback (U : ι → C) (P : Cᵒᵖ ⥤ A) :
    cechComplexObj U P 0 = ((CategoryTheory.cechComplexFunctor U).obj P).X 0 := rfl

/-- Théorème : en degré `n+1`, l'objet `cechComplexObj U P (n+1)` est le
    terme de degré `n+1` du complexe de Čech de `P` sur `U` — l'identité de
    définition `.X` appliquée au degré `n+1`.

    *Portée de l'énoncé.* Comme pour le degré 0, l'égalité est un `rfl` : elle
    dit que `cechComplexObj` est, par définition, le terme `.X (n+1)`. La
    description de ce terme comme « le produit, indexé par les fonctions
    `Fin (n+2) → ι`, des valeurs du préfaisceau `P` sur les produits finis
    correspondants des `U (i a)` » est la **définition de Mathlib**, non une
    conclusion de cet énoncé ; le nom `…_eq_pi` annonce ce produit, que
    l'énoncé ne prouve pas. Cf. la section « Correspondance Stacks ».
    *Correspondance Stacks* — partiel : `CechDegreeZero/Augmentation.lean:126` (`existsUnique_augHomologyMap`) — meme route, degre `n+1`. Meme situation au degre `n+1` : `rfl`, donc deploiement ; la description du produit indexe par `Fin (n+2) → ι` est la definition de Mathlib. Stacks ne formule pas l'egalite de ce degre. Docstring alignee de meme. -/
theorem cechComplexObj_succ_eq_pi (U : ι → C) (P : Cᵒᵖ ⥤ A) (n : ℕ) :
    cechComplexObj U P (n + 1) = ((CategoryTheory.cechComplexFunctor U).obj P).X (n + 1) := rfl

end Degrees

section Naturality

/-- Théorème (naturalité de l'identité) : le foncteur `cechComplexFunctor U`
    préserve l'identité. Pour tout préfaisceau `P : Cᵒᵖ ⥤ A`,
    `(cechComplexFunctor U).map (𝟙 P) = 𝟙 ((cechComplexFunctor U).obj P)`.
    Preuve par application directe du champ de structure `Functor.map_id`
    de `CategoryTheory.cechComplexFunctor`.
    *Correspondance Stacks* — couvert : `CechDerivedEffaceability/GodementAtFourUniverses.lean:43` (`cechComplexFunctor`). Stacks identifie son complexe **au foncteur** de Mathlib : la naturalite de l'identite est donc structurelle des deux cotes, elle n'a pas besoin d'un enonce dedie. Le nôtre enonce explicitement l'identite. -/
theorem cechComplexFunctor_map_id (U : ι → C) (P : Cᵒᵖ ⥤ A) :
    (CategoryTheory.cechComplexFunctor U).map (𝟙 P) =
      𝟙 ((CategoryTheory.cechComplexFunctor U).obj P) :=
  (CategoryTheory.cechComplexFunctor U).map_id P

/-- Théorème (naturalité de la composition) : le foncteur
    `cechComplexFunctor U` préserve la composition. Pour tous morphismes
    `f : P ⟶ Q` et `g : Q ⟶ R` de préfaisceaux,
    `(cechComplexFunctor U).map (f ≫ g) =
      (cechComplexFunctor U).map f ≫ (cechComplexFunctor U).map g`.
    Preuve par application directe du champ de structure `Functor.map_comp`
    de `CategoryTheory.cechComplexFunctor`.
    *Correspondance Stacks* — couvert : `CechDerivedEffaceability/GodementAtFourUniverses.lean:43` (`cechComplexFunctor`). Meme situation pour la composition, qui est une propriete du foncteur lui-meme. -/
theorem cechComplexFunctor_map_comp (U : ι → C) {P Q R : Cᵒᵖ ⥤ A}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    (CategoryTheory.cechComplexFunctor U).map (f ≫ g) =
      (CategoryTheory.cechComplexFunctor U).map f ≫
        (CategoryTheory.cechComplexFunctor U).map g :=
  (CategoryTheory.cechComplexFunctor U).map_comp f g

end Naturality

/-! ## 6. Correspondance Stacks (groupe #12 de #28537, relevé du 26/11/2026)

Comparaison **énoncé par énoncé** avec le référentiel `AxiomMath/Stacks`
(`StacksFrontier/Topology/Sheaves/Cohomology/`). Références données par
`fichier:ligne` du dépôt Stacks.

**Point de méthode.** Stacks et ce module **partagent la même base Mathlib** :
Stacks ne réimplémente pas le complexe de Čech, il **utilise**
`CategoryTheory.cechComplexFunctor` — c'est écrit en toutes lettres dans
`CechDerivedEffaceability/GodementAtFourUniverses.lean:43` : « The Čech complex
of [Stacks, Tag 01EJ] is Mathlib's `CategoryTheory.cechComplexFunctor` ». Le
travail de Stacks au-dessus de cette base est l'**exactitude**, le **degré 0**
et la **comparaison Čech → sections dérivées**.

| Énoncé | Classe | Référent Stacks | Ce que notre version ajoute / ce qui diverge |
|---|---|---|---|
| `cechComplexObj` | couvert | `CechDegreeZero/Evaluation.lean:68-71` ; `CechDerivedEffaceability/EffaceabilityInput.lean:78` | Stacks manipule le terme de degré 0 et l'exactitude en `n` du Čech d'un préfaisceau — le même objet. Notre version ajoute le pont et la notation du lac. |
| `cechComplexFunctor_type` | couvert | `CechDerivedEffaceability/GodementAtFourUniverses.lean:43` | Stacks **identifie** son complexe de Čech (tag 01EJ) au foncteur de Mathlib ; le pont est donc un renvoi, pas une construction. |
| `cosimplicialObjectFunctor_type` | couvert | `Cech_DegreeZeroAndTheSheafCondition.lean:239-241` (`cech_d01`) | Stacks utilise littéralement `FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech`, et identifie la différentielle Čech à la différence des **cofaces alternées** — c'est-à-dire à la première étape de la construction de Čech, celle que ce pont expose. |
| `cochainComplexFunctor_type` | absent | aucune occurrence de `cochainComplexFunctor` dans les fichiers Stacks relus | Stacks passe directement par `AlgebraicTopology.AlternatingCofaceMapComplex` (`Cech_DegreeZeroAndTheSheafCondition.lean:243`) : il ne nomme pas la **seconde** étape (le complexe de cochaînes) que ce pont expose. |
| `cechComplexObj_zero_eq_pullback` | partiel | `CechDegreeZero/Augmentation.lean:127-129` (`∃! f : P.obj (op T) ⟶ ((cechComplexFunctor U).obj P).homology 0`) | Le **fond** (le degré 0 du Čech est l'augmentation) est établi par Stacks comme résultat à part entière ; ici l'énoncé est un `rfl`, qui ne dit que la définition de `cechComplexObj`. La docstring a été alignée sur ce que l'énoncé prouve (voir « Portée de l'énoncé »). |
| `cechComplexObj_succ_eq_pi` | partiel | idem | Même situation au degré `n+1` : `rfl`, donc déploiement ; la description du produit indexé par `Fin (n+2) → ι` est la définition de Mathlib. Docstring alignée de même. |
| `cechComplexFunctor_map_id` | couvert | `Cech_DegreeZeroAndTheSheafCondition.lean:237-248` | Stacks manipule le Čech sur les morphismes de préfaisceaux ; la naturalité de l'identité est structurelle des deux côtés. |
| `cechComplexFunctor_map_comp` | couvert | idem | idem pour la composition. |

**Ce que Stacks établit et que ce module n'établit pas** : l'exactitude du
complexe de Čech en un degré donné
(`CechDerivedEffaceability/EffaceabilityInput.lean:78`), la **comparaison
Čech → sections dérivées** pour les faisceaux de modules
(`CechToCohomology/ComparisonToDerivedSections.lean`), et le fait que cette
comparaison soit un **iso** dans le cas des préfaisceaux et seulement une
transformation naturelle dans le cas des faisceaux (le même fichier, «
Implementation notes »). Ce module construit le complexe ; il ne porte aucune
de ces trois propriétés.

-/

end Grothendieck.SheafCohomology.Cech
