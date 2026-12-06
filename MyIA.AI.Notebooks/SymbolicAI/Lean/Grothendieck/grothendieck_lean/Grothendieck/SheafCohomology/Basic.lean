/-
# Hommage Grothendieck — Partie 20 : Cohomologie des faisceaux (Ext)

Alexandre Grothendieck (1928-2014).

Extension Phase 5 (#2159, EPIC #1646).

Les parties 1-19 ont etabli les fondamentaux : categories, cribles, topologies,
lois de treillis, identites de pullback, bases de faisceaux, cloture couvrante,
calibration, sous-canonicalite, topologies denses, generation de couvertures,
coherence conservative, points de site, schemas, schemas de Zariski, faisceaux
constants, exactitude a gauche, cohomologie de Cech, carres de Mayer-Vietoris,
hom interne des faisceaux.

Ce module introduit la **cohomologie des faisceaux** pour des faisceaux abeliens
sur un site (C, J), selon la definition Ext de Mathlib (SGA 4 II, Grothendieck 1957).
La cohomologie H^n(F) est definie comme le groupe Ext depuis le faisceau constant
a valeurs ULift Z vers F, conformement a la definition de Joel Riou (2024) qui
realise la cohomologie classique de SGA 4 II dans Mathlib.

Constructions clefs pontées depuis Mathlib (`CategoryTheory.Sites.SheafCohomology.Basic`) :

  - `Sheaf.H F n` : le n-ieme groupe de cohomologie d'un faisceau abelien F
  - `Sheaf.cohomologyPresheaf F n` : le prefaisceau U ↦ Ext^n(free(yoneda U), F)
  - `Sheaf.H' F n X` : cohomologie de degre n en un objet X
  - `Sheaf.H.equiv₀` : H^0(F) ≃+ F(T) quand T est terminal (sections globales)
  - `Sheaf.H.map` : l'application induite sur la cohomologie par un morphisme de faisceaux
  - `Sheaf.functorH J n` : le foncteur cohomologie Sheaf J AddCommGrp ⥤ AddCommGrp
  - Lemmes de fonctorialite : map_id, map_comp, map_add
  - Annulation : faisceau injectif -> Subsingleton H^{n+1}, faisceau nul -> Subsingleton

C'est le fondement de la machinerie cohomologique des topos de Grothendieck :
foncteurs derives, suites spectrales, et leurs applications (theorie de Hodge,
theorie des nombres, geometrie algebrique).

EPIC #1646, Phase 5 (#2159), voir #2159. Tous les `sorry`s elimines a la creation.

### Note d'accessibilite (Epics #1452/#1453)

Ce module expose **2 noncomputable def + 3 theorem** sur la cohomologie des
faisceaux (H^0 = sections globales, fonctorialite, annulation), accessibilite
progressive par 8 sections thematiques : (1) groupes de cohomologie,
(2) prefaisceau de cohomologie, (3) cohomologie de degre n en un objet,
(4) cohomologie de degre zero et sections globales, (5) application induite sur
la cohomologie, (6) foncteur cohomologie, (7) resultats d'annulation,
(8) theoremes ponts.

### Convention i18n (EPIC #4980 ratifiee par user 2026-07-04)

Ce module substantiel est apparie avec son jumeau anglais dans le fichier sibling
`Basic_en.lean` (modele sibling pair, voir PR #6154 pour le pilote sur
`Utility.lean` et #6275/#6277/#6280/#6284/#6291 pour la continuite du rollout
Phase 2+). Namespace suffix `_en` applique au fichier EN (anti-collision,
conforme code-style.md #4980).
-/

import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

universe w' w v u

namespace Grothendieck.SheafCohomology

open CategoryTheory Category Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-!
## 1. Groupes de cohomologie des faisceaux

Le groupe de cohomologie `Sheaf.H F n` d'un faisceau abelien F en degre n est
defini comme le groupe Ext depuis le faisceau constant a valeurs ULift Z vers F :

  H^n(F) = Ext^n(constantSheaf J AddCommGrp (ULift Z), F)

Cela suit la definition de Mathlib (Joel Riou, 2024) et correspond a la
cohomologie classique des faisceaux dans SGA 4 II.

Necessite `HasSheafify J AddCommGrp` et `HasExt (Sheaf J AddCommGrp)`.
-/

-- The nth cohomology group of an abelian sheaf F (Ext-based).
#check @CategoryTheory.Sheaf.H

/-!
## 2. Le prefaisceau de cohomologie

Etant donne un faisceau abelien F, `cohomologyPresheaf F n` est le prefaisceau
qui envoie U : C^op vers le groupe Ext depuis le faisceau abelien libre engendre
par yoneda.obj U vers F. C'est un prefaisceau de groupes abeliens.

Evalue en un objet terminal T, ceci recupere H^n(F) (a equivalence `H.equiv_0` pres).
-/

-- The cohomology presheaf functor (bifunctor variant).
#check @CategoryTheory.Sheaf.cohomologyPresheafFunctor

-- The cohomology presheaf: U ↦ Ext^n(free(yoneda U), F).
#check @CategoryTheory.Sheaf.cohomologyPresheaf

/-!
## 3. Cohomologie de degre n en un objet

`Sheaf.H' F n X` est la cohomologie de degre n du faisceau F sur X, definie
comme `(F.cohomologyPresheaf n).obj (op X)`.

C'est la version « locale » de la cohomologie -- elle varie fonctoriellement en X.
-/

-- Degree-n cohomology of X with values in F.
#check @CategoryTheory.Sheaf.H'

/-!
## 4. Cohomologie de degre zero et sections globales

Quand C a un objet terminal T, la cohomologie de degre zero H^0(F) est
additivement equivalente au groupe des sections globales F(T) :

  H^0(F) =+ F(T)

via `H.equiv_0`. C'est la version faisceautique de l'identification classique
H^0(X, F) = Gamma(X, F) en cohomologie des faisceaux classique.

L'equivalence est naturelle : un morphisme f : F --> G induit un carre commutatif
reliant H.map f 0 et f.app (op T).
-/

-- The additive equivalence H^0(F) =+ F(T) for terminal T.
#check @CategoryTheory.Sheaf.H.equiv₀

-- H.equiv_0 is natural in the sheaf argument.
#check @CategoryTheory.Sheaf.H.equiv₀_naturality

-- The symmetry of naturality for equiv_0.
#check @CategoryTheory.Sheaf.H.equiv₀_symm_naturality

/-!
## 5. L'application induite sur la cohomologie

Etant donne un morphisme f : F --> G de faisceaux abeliens, `H.map f n` est
l'application additive induite H^n(F) ->+ H^n(G). Cela fait de H^n un foncteur
de Sheaf J AddCommGrp vers AddCommGrp.

Proprietes cles :
  - H.map (1 F) n = id  (fonctorialite : identite)
  - H.map (f >> g) n = H.map g n . H.map f n  (fonctorialite : composition)
  - H.map (f + g) n x = H.map f n x + H.map g n x  (additivite)
-/

-- The induced map on cohomology by a sheaf morphism.
#check @CategoryTheory.Sheaf.H.map

-- Functoriality: H.map (1 F) n x = x.
#check @CategoryTheory.Sheaf.H.map_id_apply

-- Functoriality: H.map (f >> g) n x = H.map g n (H.map f n x).
#check @CategoryTheory.Sheaf.H.map_comp_apply

-- Additivity: H.map (f + g) n x = H.map f n x + H.map g n x.
#check @CategoryTheory.Sheaf.H.map_add_apply

-- Explicit unfolding: H.map f n x = x.comp (Ext.mk_0 f) (add_zero n).
#check @CategoryTheory.Sheaf.H.map_apply

/-!
## 6. Le foncteur cohomologie

`functorH J n` empaquette les groupes de cohomologie en un foncteur :

  functorH J n : Sheaf J AddCommGrp ⥤ AddCommGrp

Il envoie F vers H^n(F) et f vers H.map f n. Ce foncteur est additif
(instance `(functorH J n).Additive`).
-/

-- The cohomology functor Sheaf J AddCommGrp >> AddCommGrp.
#check @CategoryTheory.Sheaf.functorH

-- Simps lemma: (functorH J n).map f = ofHom (H.map f n).
#check @CategoryTheory.Sheaf.functorH_map

/-!
## 7. Resultats d'annulation

Deux resultats d'annulation cles :

1. **Faisceau injectif** : si F est injectif, alors H^{n+1}(F) est un subsingleton
   (au plus un element) pour tout n. Cela reflete le fait classique que les
   objets injectifs n'ont pas de cohomologie superieure.
   (Instance dans Mathlib : instance anonyme `[Injective F] : Subsingleton (H F (n + 1))`)

2. **Faisceau nul** : si F est l'objet zero, alors H^n(F) est un subsingleton
   pour tout n. La cohomologie du faisceau nul s'annule en tous les degres.
-/

-- Zero sheaf -> Subsingleton H^n(F).
#check @CategoryTheory.Sheaf.subsingleton_H_of_isZero

/-!
## 8. Theoremes ponts

Theoremes ponts connectant la cohomologie Ext de Mathlib a la verification concrete.
-/

/-- Theoreme pont : la cohomologie de degre zero H^0(F) est additivement
    equivalente aux sections globales F(T) quand T est terminal. C'est
    l'identification fondamentale H^0 = Gamma en cohomologie des faisceaux.
    *Correspondance Stacks* — partiel : `CechDegreeZero/Evaluation.lean:136` (`existsUnique_cechRestrictionHomologyMap`, tag 01EP). Meme fait : la cohomologie de degre 0 est le groupe des sections. Ecart : Stacks l'etablit pour le Cech d'un **recouvrement** de modules sur un espace, avec un isomorphisme **unique** compatible aux restrictions (d'ou le `∃!`) ; nous le donnons pour le `H⁰` **par Ext** d'un faisceau abelien sur un site, via `Sheaf.H.equiv₀`, sans la compatibilite aux restrictions. -/

noncomputable def H0_equiv_global_sections
    (F : Sheaf J AddCommGrpCat.{w}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] :
    CategoryTheory.Sheaf.H F 0 ≃+ F.obj.obj (op T) :=
  CategoryTheory.Sheaf.H.equiv₀ F hT

/-- Theoreme pont : le foncteur cohomologie est additif. Pour tous f : F --> G
    et g : F --> G, l'application induite sur la cohomologie verifie
    H.map (f + g) n x = H.map f n x + H.map g n x.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:120` (`cohomology_map_app`). Stacks ecrit l'application induite par `f : F ⟶ G` sous la forme `((Sheaf.cohomologyPresheafFunctor J n).map f).app (op X) = (Ext.mk₀ f).postcomp ...` : c'est exactement l'application `H.map` du lac. Ce que notre version ajoute : l'enonce est **nomme** et son additivite est enoncee explicitement (Stacks s'en sert comme outil, sans l'ecrire). -/

theorem H_map_add {F G : Sheaf J AddCommGrpCat.{w}} (f g : F ⟶ G)
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {n : ℕ} (x : CategoryTheory.Sheaf.H F n) :
    CategoryTheory.Sheaf.H.map (f + g) n x =
      CategoryTheory.Sheaf.H.map f n x + CategoryTheory.Sheaf.H.map g n x :=
  CategoryTheory.Sheaf.H.map_add_apply f g x

/-- Theoreme pont : le foncteur cohomologie respecte la composition.
    H.map (f >> g) n = H.map g n . H.map f n.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:138` (`Ext.comp_assoc_of_third_deg_zero`). Stacks etablit l'associativite de la composition des `Ext.mk₀` — c'est l ingredients de la naturalite de la connexion. Notre version nomme l'enonce de composition. -/

theorem H_map_comp {F G G' : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (g : G ⟶ G')
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {n : ℕ} (x : CategoryTheory.Sheaf.H F n) :
    CategoryTheory.Sheaf.H.map (f ≫ g) n x =
      CategoryTheory.Sheaf.H.map g n (CategoryTheory.Sheaf.H.map f n x) :=
  CategoryTheory.Sheaf.H.map_comp_apply f g x

/-- Theoreme pont : le foncteur cohomologie respecte les identites.
    H.map (1 F) n x = x.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:120` (`cohomology_map_app`). Meme formule que pour l'additivite : l'application induite par `1` est `Ext.mk₀ (1).postcomp`. Notre version nomme l'enonce d'identite. -/

theorem H_map_id (F : Sheaf J AddCommGrpCat.{w})
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {n : ℕ} (x : CategoryTheory.Sheaf.H F n) :
    CategoryTheory.Sheaf.H.map (𝟙 F) n x = x :=
  CategoryTheory.Sheaf.H.map_id_apply x


/-- Bridge : le bifoncteur cohomologie prefaisceautique
    `(F, U) ↦ Ext^n(free(yoneda U), F)`. β-equivalent au field
    `Sheaf.cohomologyPresheafFunctor`.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:121` (`Sheaf.cohomologyPresheafFunctor`). Stacks utilise litteralement `Sheaf.cohomologyPresheafFunctor J n` (ici :121, et encore :123, :130, :131). Notre version ajoute le **pont nomme** et la notation du lac. -/

noncomputable def cohomologyPresheafFunctor_field
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (n : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  CategoryTheory.Sheaf.cohomologyPresheafFunctor J n

/-- Bridge : le prefaisceau de cohomologie
    `U ↦ Ext^n(free(yoneda U), F)`. β-equivalent au field
    `Sheaf.cohomologyPresheaf`.
    *Correspondance Stacks* — couvert : `MayerVietoris/ColimitDescent.lean:221` (`cohomologyPresheaf`). Stacks manipule litteralement `F.cohomologyPresheaf n` (ici :221, et sa naturalite :230-247). Notre version ajoute le pont. -/

noncomputable def cohomologyPresheaf_field
    (F : Sheaf J AddCommGrpCat.{v})
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w'} :=
  CategoryTheory.Sheaf.cohomologyPresheaf F n

/-- Bridge : naturalite de l'equivalence H^0 =+ Gamma. Pour un morphisme
    f : F ⟶ G de faisceaux abeliens, et un element x : H^0(F), on a
    `f.hom.app (op T) (H.equiv_0 F hT x) = H.equiv_0 G hT (H.map f 0 x)`.
    β-equivalent au lemma `Sheaf.H.equiv_0_naturality`.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:128` (`mayerVietoris_delta_naturality`, tag 01EB « functoriality »). Stacks etablit la naturalite de la **connexion** dans le faisceau de coefficients ; le foncteur `Ext.mk₀` qui la porte est celui de notre application induite. Notre version enonce la naturalite de `equiv₀` lui-meme. -/

theorem equiv₀_naturality_field
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {T : C} (hT : IsTerminal T) {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    (x : CategoryTheory.Sheaf.H F 0) :
    f.hom.app (op T) (CategoryTheory.Sheaf.H.equiv₀ F hT x) =
      CategoryTheory.Sheaf.H.equiv₀ G hT (CategoryTheory.Sheaf.H.map f 0 x) :=
  CategoryTheory.Sheaf.H.equiv₀_naturality hT f x

/-- Bridge : naturalite du symm de l'equivalence H^0 =+ Gamma. Pour un morphisme
    f : F ⟶ G, et un element x : F(T), on a
    `H.map f 0 ((H.equiv_0 F hT).symm x) = (H.equiv_0 G hT).symm (f.hom.app (op T) x)`.
    β-equivalent au lemma `Sheaf.H.equiv_0_symm_naturality`.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:128` (`mayerVietoris_delta_naturality`). Meme enonce, dans l'autre sens de l'equivalence : Stacks l'ecrit dans le sens de la connexion, nous dans celui de `equiv₀⁻¹`. -/

theorem equiv₀_symm_naturality_field
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {T : C} (hT : IsTerminal T) {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    (x : F.obj.obj (op T)) :
    CategoryTheory.Sheaf.H.map f 0 ((CategoryTheory.Sheaf.H.equiv₀ F hT).symm x) =
      (CategoryTheory.Sheaf.H.equiv₀ G hT).symm (f.hom.app (op T) x) :=
  CategoryTheory.Sheaf.H.equiv₀_symm_naturality hT f x

/-- Bridge : unfolding explicite de H.map. Pour f : F ⟶ G, n : ℕ et
    x : H^n(F), on a `H.map f n x = x.comp (Ext.mk_0 f) (add_zero n)`.
    β-equivalent au lemma `Sheaf.H.map_apply`.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:120` (`cohomology_map_app`). Meme unfolding que Stacks : `Ext.mk₀ f` postcompose, `add_zero n` en queue. Notre version nomme l'enonce. -/

theorem map_apply_field {F G : Sheaf J AddCommGrpCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    (f : F ⟶ G) {n : ℕ} (x : CategoryTheory.Sheaf.H F n) :
    CategoryTheory.Sheaf.H.map f n x =
      x.comp (CategoryTheory.Abelian.Ext.mk₀ f) (add_zero n) :=
  CategoryTheory.Sheaf.H.map_apply f x

/-- Bridge : simps lemma pour le foncteur cohomologie. Pour J une topologie
    de Grothendieck, n : ℕ et f : F ⟶ G, on a
    `(functorH J n).map f = ofHom (H.map f n)`.
    β-equivalent au lemma `Sheaf.functorH_map`.
    *Correspondance Stacks* — absent : aucun : `Sheaf.functorH` n'apparait dans les fichiers Stacks relus (corpus `StacksFrontier/Topology/Sheaves/Cohomology/`). Stacks manipule les objets de cohomologie par le **prefaisceau** et par la suite contravariante `Ext`, jamais par un foncteur a valeurs dans `AddCommGrpCat`. L'embryon `functorH` est donc propre a Mathlib et a notre pont : l'enonce est **declare absent** chez Stacks, et on le garde. -/

theorem functorH_map_field (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) {n : ℕ} :
    (CategoryTheory.Sheaf.functorH J n).map f =
      AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map f n) :=
  CategoryTheory.Sheaf.functorH_map J n f

/-- Bridge : faisceau nul -> Subsingleton H^n(F). Pour F un faisceau abelien
    isZero et n : ℕ, H^n(F) est un Subsingleton (la cohomologie du faisceau nul
    s'annule en tous les degres). β-equivalent au lemma
    `Sheaf.subsingleton_H_of_isZero`.
    *Correspondance Stacks* — absent : aucun enonce analogue dans les fichiers Stacks relus. L'annulation de la cohomologie du faisceau nul n'est pas formulee chez Stacks ; elle y est sous-entendue par le foncteur de `Ext` applique au zero. On garde l'enonce, on le **declare absent**. -/

theorem subsingleton_H_of_isZero_field
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {F : Sheaf J AddCommGrpCat.{w}} (h : Limits.IsZero F) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H F n) :=
  CategoryTheory.Sheaf.subsingleton_H_of_isZero h n

/-- Construction pont : la cohomologie prefaisceautique en un objet X.
    C'est `(F.cohomologyPresheaf n).obj (op X)`, la cohomologie de degre n
    de X a valeurs dans F.
    *Correspondance Stacks* — couvert : `MayerVietoris/LongExactSequence.lean:121` (`Sheaf.cohomologyPresheafFunctor`, evalue en `op S.X₄` et `op S.X₁` :129-131). Stacks evalue la cohomologie **en un objet** : c'est exactement `Sheaf.H' F n X`. Notre version ajoute le pont et la notation du lac. -/

noncomputable def cohomologyAt
    (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (X : C)
    [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})] :
    AddCommGrpCat.{w'} :=
  CategoryTheory.Sheaf.H' F n X

/-! ## 9. Correspondance Stacks (groupe #12 de #28537, relevé du 26/11/2026)

Comparaison **énoncé par énoncé** entre ce module et le référentiel
`AxiomMath/Stacks` (`StacksFrontier/Topology/Sheaves/Cohomology/`). Chaque
référence est donnée par `fichier:ligne` du dépôt Stacks.

**Point de méthode.** Stacks et ce module **partagent la même base Mathlib** :
la cohomologie par Ext de Riou (`Mathlib.CategoryTheory.Sites.SheafCohomology.Basic`).
Stacks n'est donc pas un doublon de ce module, c'est un *client* de cette base,
auquel il ajoute des résultats propres (étiquette de tag, injectivité de
l'inclusion de tête, naturalité de la connexion). Le tableau ci-dessous dit
pour chaque énoncé si Stacks l'établit, l'établit sous une autre forme, ou
ne l'établit pas.

| Énoncé | Classe | Référent Stacks | Ce que notre version ajoute / ce qui diverge |
|---|---|---|---|
| `H0_equiv_global_sections` | partiel | `CechDegreeZero/Evaluation.lean:136` — `existsUnique_cechRestrictionHomologyMap` (tag 01EP) | Même fait : la cohomologie de degré 0 est le groupe des sections. Écart : Stacks le donne pour le **complexe de Čech d'un recouvrement** de modules sur un espace, et son isomorphisme est *unique et compatible aux restrictions* ; nous le donnons pour le `H⁰` **par Ext** d'un faisceau abélien sur un site, via l'équivalence additive `Sheaf.H.equiv₀`, sans la compatibilité aux restrictions. |
| `H_map_add` | couvert | `MayerVietoris/LongExactSequence.lean:121-122` — `cohomology_map_app` | Stacks transporte l'application induite par `f : F ⟶ G` par `(Ext.mk₀ f).postcomp …` : c'est la même application que `Sheaf.H.map`. Ce que notre version ajoute : le **pont nommé** et l'additivité explicite, que Stacks n'énonce pas (il s'en sert comme Brioullon). |
| `H_map_comp` | couvert | `MayerVietoris/LongExactSequence.lean:121-122` et `:139` (`Ext.comp_assoc_of_third_deg_zero`) | La composition des `Ext.mk₀` est la composition des `H.map`. Notre version nomme l'énoncé. |
| `H_map_id` | couvert | `MayerVietoris/LongExactSequence.lean:121-122` | L'identité de `Ext` est l'identité de `H.map`. Notre version nomme l'énoncé. |
| `cohomologyPresheafFunctor_field` | couvert | `MayerVietoris/LongExactSequence.lean:121` | Stacks utilise littéralement `Sheaf.cohomologyPresheafFunctor J n`. Notre version ajoute le **pont** (et le nom du lac). |
| `cohomologyPresheaf_field` | couvert | `MayerVietoris/ColimitDescent.lean:221` | Stacks manipule littéralement `F.cohomologyPresheaf n` (et sa naturalité, `:230-247`). Notre version ajoute le pont. |
| `equiv₀_naturality_field` | couvert | `MayerVietoris/LongExactSequence.lean:129-132` — `mayerVietoris_delta_naturality` | La naturalité de l'application induite en `F` est établie par Stacks pour la connexion ; le foncteur `Ext.mk₀` qui la porte est le même. Notre version énonce la naturalité de `equiv₀` lui-même. |
| `equiv₀_symm_naturality_field` | couvert | `MayerVietoris/LongExactSequence.lean:129-132` | idem, dans l'autre sens de l'équivalence. |
| `map_apply_field` | couvert | `MayerVietoris/LongExactSequence.lean:120-124` | Le même unfolds : `Ext.mk₀ f` postcomposé, `add_zero n` en queue. Notre version nomme l'énoncé. |
| `functorH_map_field` | absent | aucun : `Sheaf.functorH` n'apparaît pas dans les fichiers Stacks relus (recherche sur le corpus `StacksFrontier/Topology/Sheaves/Cohomology/`) | Stacks manipule les objets de cohomologie par le **préfaisceau** et par la suite contravariante `Ext`, jamais par un foncteur à valeurs dans `AddCommGrpCat`. L'embryon `functorH` est donc propre à Mathlib et à notre pont. |
| `subsingleton_H_of_isZero_field` | absent | aucun énoncé analogue dans les fichiers Stacks relus | L'annulation de la cohomologie du faisceau nul n'est pas formulée chez Stacks ; elle y est sous-entendue par le foncteur de `Ext` appliqué au zéro. On garde l'énoncé, on le déclare. |
| `cohomologyAt` | couvert | `MayerVietoris/LongExactSequence.lean:131-132` | Stacks évalue la cohomologie **en un objet** (`op S.X₄`, `op S.X₁`) : c'est exactement `Sheaf.H' F n X`. Notre version ajoute le pont et la notation du lac. |

-/

end Grothendieck.SheafCohomology
