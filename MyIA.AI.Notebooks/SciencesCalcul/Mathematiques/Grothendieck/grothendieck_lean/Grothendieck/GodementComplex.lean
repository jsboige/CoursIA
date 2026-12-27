/-
Copyright (c) 2026 CoursIA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Grothendieck.GodementExactness
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Le complexe de Godement : l'itération du pas canonique à tous les degrés

Partie 92 — la frontière nommée par les Parties 90 et 91. La Partie 89 a posé
le **pas canonique** `godementStep f = cokernel.π f ≫ toGodement (coker f)` et
sa null-composition `f ≫ godementStep f = 0` ; les Parties 89-90 en ont tiré
les différentielles `d⁰` et `d¹` avec `d⁰ ≫ d¹ = 0` ; la Partie 91 a établi
l'exactitude du début (`exact_toGodement_godementCanonicalDZero`). Ce module
itére le pas **à tous les degrés** et assemble le résultat en un objet
`CochainComplex` [God58, Chap. II §4.1].

## La chaîne des différentielles

1. `godementDChain F` : la chaîne des différentielles comme suite de flèches
   (`Arrow`), par récursion sur le degré — le degré `n + 1` est le pas
   canonique de la flèche de degré `n` : `d^{n+1} := godementStep dⁿ`. C'est
   l'itération exacte de la construction de [God58], chaque flèche passant par
   le conoyau de la précédente — le contraste avec la Partie 87 : la suite des
   unités itérées n'est **pas** un complexe, celle des pas canoniques l'est.
2. `godementCanonicalObj F n` et `godementCanonicalD F n` : le terme de degré
   `n` et la différentielle `X n ⟶ X (n+1)` extraits de la chaîne, avec les
   lemmes `rfl` de recalage sur les notations des Parties 89-90
   (`godementCanonicalD_zero`, `godementCanonicalD_one`, `godementCanonicalD_succ`).
3. `godementCanonicalD_comp_zero` : **la null-composition à tout degré** —
   `dⁿ ≫ d^{n+1} = 0` pour tout `n`, instance immédiate de
   `comp_godementStep_zero` (Partie 89) appliquée au degré `n`.
4. `godementCanonicalComplex F` : l'assemblage en `CochainComplex` indexé par
   `ℕ`, via le constructeur canonique `CochainComplex.of` de Mathlib, avec les
   lemmes d'interface `godementCanonicalComplex_X_zero`,
   `godementCanonicalComplex_d_zero`, `godementCanonicalComplex_d_one`.
5. `toGodement_comp_godementCanonicalD` : le début du complexe augmenté —
   `μ ≫ d⁰ = 0`, réénoncé de la Partie 89 dans les notations itérées.

## La fonctorialité en `F` (Parties 96-97)

`godementCanonicalComplexMap` : pour un morphisme de préfaisceaux `η : F ⟶ G`,
le morphisme de complexes canoniques — la frontière nommée par la Partie 95
(la Partie 92 avait posé l'objet, pas l'action sur les morphismes). La
récurrence porte l'état complet du carré (morphisme de `Arrow` : les deux
verticales et leur commutation), car `cokernel.map` exige la verticale
droite **en donnée** — la récurrence naïve est circulaire. L'identité est
respectée (`godementCanonicalComplexMap_id`). La composition l'est depuis la
Partie 97 (`godementCanonicalComplexMap_comp`). **Non posé** : la suite
exacte longue (frontière nommée par la Partie 95), pour la fonctorialité de
la cohomologie de Godement.

## Ce que cette Partie pose vs. ce qu'elle laisse ouvert

**Posé** : la récursion `d^{n+1} = godementStep dⁿ` à tous les degrés, la
null-composition `dⁿ ≫ d^{n+1} = 0` pour tout `n`, et l'objet
`godementCanonicalComplex : CochainComplex … ℕ` — la résolution canonique de
Godement existe maintenant **comme objet complexe**, pas seulement comme suite
de flèches épinglées degré par degré.

**Non posé** — frontière nommée de la Partie 93 : l'**acyclicité**
`Hⁿ(C⁰) = 0` pour `n ≥ 1` ([God58] II Th. 5.2.1). Elle exigera l'exactitude en
chaque degré — c'est-à-dire l'itération de `exact_toGodement_godementCanonicalDZero`
(P91, non encore mergée) le long de la chaîne — puis le passage à l'homologie.
Le complexe augmenté `F ⟶ C⁰F ⟶ C⁰(coker μ) ⟶ ⋯` comme **résolution** de `F`
(la quasi-isomorphisme) suit l'acyclicité et n'est pas abordé ici.

## Références

* [God58] R. Godement, *Topologie algébrique et théorie des faisceaux*,
  Hermann, 1958, chap. II §4.1.

## Correspondance Stacks (groupe « le complexe » — #29220)

Lecture de `AxiomMath/Stacks` au commit `f56a316d` (2026-11-18), sur
l'**arborescence locale** `StacksFrontier/Topology/Sheaves/` — 1 756
fichiers `.lean`, tous présents sur le disque — et sur les sept fichiers
nommés d'après Godement ou les faisceaux flasques qui vivent hors de ce
dossier (2 934 lignes, lues par `git show` sur un clone partiel). Les
chemins de la table sont relatifs à `StacksFrontier/Topology/Sheaves/` :
`Basic.lean`, `Stalk.lean` et `StalkHomotopy.lean` sont ceux de
`Cohomology/GodementResolution`, et `GodementBoundedBelowResolution.lean` se
lit depuis `StacksFrontier/`. Dans les deux paragraphes qui suivent la
table, les chemins sont écrits en entier, depuis
`StacksFrontier/Topology/Sheaves/` ou, pour les deux fichiers hors dossier,
depuis `StacksFrontier/`. Le critère de classement est le **contenu**,
jamais le seul nom : « couvert » — Stacks énonce le même fait, un écart de
cadre ne déclasse pas ; « partiel » — même contenu, autre forme ou autre
route ; « absent » — aucun énoncé nommé dans le périmètre lu, le pendant
cité entre parenthèses ; « divergent » — même mot, deux objets (aucun ici).

Les **81 énoncés publics** du module sont classés un par un ; le lemme
`private` `jointlyReflectIsomorphisms_evaluationPresheaf` est une brique
d'implémentation, sans contrepartie à classer chez Stacks.

| Énoncé | Classe | Référent Stacks | Ce que notre version ajoute |
|---|---|---|---|
| `godementDChain` | partiel | `Cohomology/GodementResolution/Basic.lean:329` `resolutionComplex` ; `Cohomology/GodementResolution/Basic.lean:429` `godementSimplicial_left_obj` | chez Stacks, le complexe est le complexe de Moore (faces alternées) de l'objet cosimplicial de Godement et le terme de degré `n` est l'itérée `(f_* f^*)^{n+1}` (`Basic.lean:482` `godementComplexEvalIso`) ; ici la chaîne est une suite de flèches (`Arrow`) définie par récurrence sur le degré, chaque flèche passant par le conoyau de la précédente (`d^{n+1} = godementStep dⁿ`) |
| `godementCanonicalObj` | partiel | `Basic.lean:482` `godementComplexEvalIso` | le terme de degré `n` est l'itérée `(f_* f^*)^{n+1} F` chez Stacks ; ici c'est `C⁰` du conoyau de la différentielle précédente — même contenu, autre route, sans comonade ni espace annelé |
| `godementCanonicalD` | partiel | `Basic.lean:329` `resolutionComplex` | la différentielle du complexe de Godement est chez Stacks une face alternée du complexe de Moore ; ici c'est le **pas canonique** appliqué à la différentielle précédente |
| `godementCanonicalObj_zero` | absent | — (aucun pendant : recalage `rfl` entre deux notations du lac) | le lemme `rfl` qui identifie l'étage de degré 0 au préfaisceau de Godement de `F` ; chez Stacks le terme de degré 0 n'est pas défini par récurrence, l'égalité n'a pas d'objet |
| `godementCanonicalObj_succ` | absent | — (idem) | le lemme `rfl` de la récurrence des termes ; l'itérée de Stacks n'a pas d'égalité à recaler |
| `godementCanonicalD_zero` | absent | — (idem) | le recalage `rfl` entre la différentielle de la chaîne et la notation `d⁰` de la Partie 89 ; Stacks n'a pas de double notation à réconcilier |
| `godementCanonicalD_one` | absent | — (idem) | le recalage `rfl` entre la différentielle de la chaîne et la notation `d¹` de la Partie 90 ; Stacks n'a pas de double notation à réconcilier |
| `godementCanonicalD_succ` | absent | — (le pendant le plus proche : `StalkHomotopy.lean:155` `godementSimplicial_δ`) | la formule de récurrence `d^{n+1} = godementStep dⁿ` ; chez Stacks les différentielles sont les faces `δ` de l'objet cosimplicial, données d'un seul trait |
| `godementCanonicalD_comp_zero` | partiel | `Basic.lean:466` `godementComplex` (la null-composition est portée par le type `CochainComplex`) | la null-composition **prouvée** à chaque degré, pour la récurrence `d^{n+1} = godementStep dⁿ` |
| `toGodement_comp_godementCanonicalD` | partiel | `Basic.lean:337` `resolutionAugmentationCondition` ; `Basic.lean:475` `godementAugmentation` | chez Stacks, la null-composition de l'augmentation avec `d⁰` est une condition **posée** sur un objet cosimplicial augmenté quelconque d'endofoncteurs ; ici elle est **prouvée** pour l'unité `μ = toGodement F`, sur des préfaisceaux de groupes abéliens |
| `godementCanonicalComplex` | partiel | `Basic.lean:466` `godementComplex` ; `Basic.lean:329` `resolutionComplex` | l'assemblage en `CochainComplex` indexé par `ℕ`, au niveau **préfaisceau** de groupes abéliens, sans espace annelé ni faisceau de modules — la forme que les tranches suivantes consomment (tiges, flascuité) sans faisceification |
| `godementCanonicalComplex_X` | absent | — (le pendant le plus proche : `Basic.lean:482` `godementComplexEvalIso`) | l'interface `rfl` entre le complexe assemblé et la chaîne des termes ; chez Stacks le terme est l'itérée, l'égalité n'a pas d'objet |
| `godementCanonicalComplex_X_zero` | absent | — (idem) | l'interface `rfl` qui identifie l'étage 0 du complexe assemblé au préfaisceau de Godement de `F` |
| `godementCanonicalComplex_d` | absent | — (idem) | l'interface `rfl` qui identifie la différentielle du complexe assemblé à celle de la chaîne |
| `godementCanonicalComplex_d_zero` | absent | — (idem) | l'interface `rfl` du degré 0 de l'assemblage |
| `godementCanonicalComplex_d_one` | absent | — (idem) | l'interface `rfl` du degré 1 de l'assemblage |
| `stalk_exact_godementCanonicalD` | **couvert** | `StalkHomotopy.lean:520` `homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)) ; `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (clause (3)) | le degré `n` **isolé** — la suite courte des images de `dⁿ` en tige est exacte — sans hypothèse de faisceau, sur des préfaisceaux de groupes abéliens |
| `isZero_stalk_homology_godementCanonicalComplex` | **couvert** | `StalkHomotopy.lean:520` `homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)) ; `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (clause (3)) | la lecture isolée `Hⁿ = 0` degré par degré, dans la forme inconditionnelle que les tranches suivantes réutilisent ; l'énoncé de Stacks porte sur le complexe augmenté d'un seul faisceau |
| `isFlasque_godementCanonicalComplex` | **couvert** | `Basic.lean:499` `isFlasque_godementComplex` ; `Basic.lean:276` `isFlasque_iterate_modulePullbackPushforward` (0FKS : chaque terme est un module flasque) | la flascuité **étage par étage** au niveau préfaisceau (`TopCat.Presheaf.IsFlasque`), pour la construction par pas canoniques, sans faisceification |
| `godementStep_map` | partiel | `StalkHomotopy.lean:155` `godementSimplicial_δ` ; `StalkHomotopy.lean:165` `godementSimplicial_σ` | la naturalité du pas canonique pour un **carré commutatif quelconque** de préfaisceaux, obtenue par `cokernel.map` ; chez Stacks elle vient de ce que les faces et les dégénérescences sont des transformations naturelles de la comonade de Godement (`Basic.lean:416` `godementComonad`, `:422` `godementSimplicial`) |
| `cokernel_map_self_id` | absent | — (aucun pendant : brique de la route par conoyaux) | une brique de la route par conoyaux — l'identité du morphisme induit sur le conoyau d'un carré identité, prouvée par `cokernel.map_id` ; Stacks ne construit pas par conoyaux |
| `godementDChainMap` | partiel | `Basic.lean:466` `godementComplex` (l'action sur les morphismes est portée par la structure de foncteur) ; `Basic.lean:518` `exists_functorial_flasque_godementComplex` | l'action sur les flèches **écrite** : un morphisme de `Arrow` à chaque degré, dont la récurrence porte les deux verticales et leur commutation en donnée (sans autoréférence) |
| `godementDChainMap_zero_right` | absent | — (aucun pendant : lecture de la définition récursive) | la verticale droite de l'action au degré 0, lue sur la définition ; Stacks tient l'action de la structure de foncteur |
| `godementDChainMap_succ_right` | absent | — (idem) | la verticale droite de l'action au degré `n + 1`, lue sur la définition récursive |
| `godementCanonicalMap` | partiel | `Basic.lean:466` `godementComplex` (l'action sur les morphismes est portée par la structure de foncteur) | le morphisme de chaque terme, **défini explicitement** degré par degré par la récurrence, là où Stacks le tient de la fonctorialité de l'itérée |
| `godementCanonicalMap_zero` | absent | — (aucun pendant : lecture de la définition) | la flèche de l'action au degré 0, lue sur la définition (`rfl`) |
| `godementCanonicalD_map` | partiel | `Basic.lean:466` `godementComplex` (la commutation avec la différentielle est portée par le type `CochainComplex`) | la commutation avec la différentielle **prouvée** degré par degré, pour la définition explicite du lac |
| `godementCokernelMap` | absent | — (aucun pendant : brique de la route par conoyaux) | le morphisme induit sur les conoyaux des différentielles — intermédiaire de la récurrence par pas canoniques, sans objet chez Stacks |
| `godementCanonicalMap_succ_two` | absent | — (aucun pendant : lecture de la définition) | la flèche de l'action au degré `n + 2`, lue sur la définition (`rfl`) |
| `godementCanonicalMap_one` | absent | — (idem) | la flèche de l'action au degré 1, lue sur la définition |
| `godementCanonicalComplexMap` | partiel | `Basic.lean:466` `godementComplex` ; `Basic.lean:518` `exists_functorial_flasque_godementComplex` (0FKS : le complexe fonctoriel à termes flasques) | le morphisme de complexes **assemblé** à partir des flèches de termes, en préfaisceaux de groupes abéliens |
| `godementCanonicalComplexMap_f` | absent | — (aucun pendant : lecture de la définition) | la composante en degré `n` du morphisme de complexes, lue sur l'assemblage (`rfl`) |
| `godementCanonicalMap_id` | partiel | `Basic.lean:466` `godementComplex` (l'identité est portée par la structure de foncteur) | la loi d'identité **prouvée** par récurrence sur le degré, pour la définition explicite du lac |
| `godementCanonicalComplexMap_id` | partiel | `Basic.lean:466` `godementComplex` (l'identité est portée par la structure de foncteur) | la loi d'identité au niveau des complexes assemblés |
| `cokernel_map_comp` | absent | — (aucun pendant : brique de la route par conoyaux) | la composition des morphismes induits sur les conoyaux de deux carrés composables, prouvée par la propriété universelle du conoyau (`Cofork.IsColimit.hom_ext`) ; sans objet chez Stacks |
| `godementCanonicalMap_comp` | partiel | `Basic.lean:466` `godementComplex` (la composition est portée par la structure de foncteur) | la loi de composition **prouvée** degré par degré, la récurrence appariée de celle de l'identité |
| `godementCanonicalComplexMap_comp` | partiel | `Basic.lean:466` `godementComplex` (la composition est portée par la structure de foncteur) | la loi de composition au niveau des complexes assemblés |
| `godementHomApp_zero_mor` | absent | — (le pendant le plus proche : `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | la forme **appliquée** — sur une section, en un ouvert, par le foncteur tige ; Stacks énonce la préservation des morphismes nuls pour le foncteur complexe de Godement, sans la couche des sections |
| `godementMapHom_zero` | **couvert** | `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex` (hors de `Topology/Sheaves/`) | le degré 0 seul, isolé, sur des préfaisceaux de groupes abéliens |
| `godementFunctor_preservesZeroMorphisms` | **couvert** | `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex` (hors de `Topology/Sheaves/`) | l'instance pour le seul foncteur `C⁰` (degré 0), sans hypothèse de faisceau |
| `godementHomApp_surjective_of_epi` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les épimorphismes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation`) | la surjectivité **sur les sections** : chaque composante est surjective sur la tige et une préimage par composante est une section de Godement — la liberté du produit des germes |
| `epi_godementMapHom_of_epi` | absent | — (idem) | la montée catégorielle : `C⁰ φ` est un épimorphisme pour tout épimorphisme `φ` de préfaisceaux |
| `comp_app_godementMapHom` | absent | — (le pendant le plus proche : `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | la null-composition de l'image `C⁰` d'un complexe court, **lue sur les sections** — conséquence de la préservation des morphismes nuls et de la composition, que Stacks n'écrit pas à ce niveau |
| `exact_godementHomApp` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve l'exactitude à travers un complexe court ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation`) | l'exactitude de l'image `C⁰` d'un complexe court de préfaisceaux, **sur les sections** : toute section dont l'image s'annule admet une préimage |
| `exact_app_godementMapHom` | absent | — (idem) | la même exactitude, en complexe court de groupes abéliens évalué en un ouvert |
| `shortExact_app_godementMapHom` | absent | — (idem) | la suite courte exacte des sections de l'image `C⁰`, en un ouvert |
| `shortComplex_app_zero` | absent | — (aucun énoncé nommé chez Stacks sur l'évaluation d'un complexe court de préfaisceaux en un ouvert) | l'évaluation en un ouvert d'un complexe court de préfaisceaux est un complexe court : brique de calcul du lac |
| `parallelPair_comp_zero_eval` | absent | — (le pendant le plus proche : `Cohomology/MayerVietoris/ColimitDescent.lean:64` `jointlyFaithful_evaluation`) | l'évaluation en un ouvert de la paire parallèle `(g, 0)` : brique de transport des limites, sans énoncé correspondant chez Stacks |
| `parallelPair_zero_comp_eval` | absent | — (idem) | l'évaluation en un ouvert de la paire parallèle `(0, f)` : la même brique, pour l'autre orientation |
| `kernel_ι_app` | absent | — (idem) | l'injection du noyau, transportée par l'isomorphisme `limitObjIsoLimitCompEvaluation` : brique de calcul |
| `cokernel_π_app` | absent | — (idem) | la projection du conoyau de la paire `(0, f)`, transportée par `colimitObjIsoColimitCompEvaluation` : brique de calcul |
| `cokernel_π_app'` | absent | — (idem) | la projection du conoyau de la paire `(f, 0)` : la même brique, pour l'autre orientation |
| `shortComplex_exact_iff_app` | partiel | `Cohomology/MayerVietoris/ColimitDescent.lean:71` `shortComplex_exact_of_pointwise` ; `Cohomology/MayerVietoris/ColimitDescent.lean:64` `jointlyFaithful_evaluation` | l'**équivalence** entre l'exactitude et l'exactitude en chaque ouvert, pour un complexe court de préfaisceaux de groupes abéliens — Stacks énonce le sens suffisant, déduit de la même équivalence générique des foncteurs d'évaluation |
| `shortExact_map_godementFunctor` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | la suite courte exacte image par `ShortComplex.map godementFunctor`, au niveau des préfaisceaux |
| `godementCanonicalMap_comp_zero_zero` | absent | — (le pendant le plus proche : `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | la nullité des flèches d'étages en degré 0, dans la construction par pas canoniques : l'image `C⁰` d'un complexe court est un complexe court |
| `godementDChainMap_succ_left` | absent | — (aucun pendant : lecture de la définition récursive) | la verticale gauche de l'action au degré `n + 1`, lue sur la définition |
| `godementCokernelMap_comp` | absent | — (aucun pendant : brique de la route par conoyaux) | la nullité des flèches induites sur les conoyaux, sous l'hypothèse de nullité au degré suivant — le chaînon de la récurrence dans la route par pas canoniques |
| `godementCokernelMap_comp_rank_one` | absent | — (idem) | le cas de rang 1 de la même nullité, écrit sur `cokernel.map` |
| `godementCanonicalMap_comp_zero_one` | absent | — (le pendant le plus proche : `AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64` `preservesZeroMorphisms_godementComplex`) | la nullité des flèches d'étages en degré 1 |
| `godementCanonicalMap_comp_zero` | absent | — (idem) | la nullité des flèches d'étages à tout degré `n` |
| `shortExact_godementMapHom` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | la suite courte exacte des images `C⁰`, au niveau préfaisceau, sans hypothèse de faisceau |
| `shortExact_stalk_godementMapHom` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3)) ; le transport de l'exactitude en tige est `Modules/Exactness.lean:77` `exact_iff_stalkShortComplex_exact` et `Sheaf/Abelian.lean:75` `shortExact_of_stalk`) | la suite courte exacte des images `C⁰`, **lue en tige** |
| `shortExact_stalk_godementCanonicalMap_zero` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3)) ; le calcul `Stalk.lean:156` `singleConstantHomotopyEquiv` porte sur le complexe de Moore d'un objet cosimplicial **constant**, ramené au complexe concentré en degré `0` — non sur l'image `C⁰` d'une suite exacte courte) | la rangée de degré 0 des complexes canoniques, lue en tige — le même énoncé que le précédent, dans les notations des complexes assemblés |
| `shortExact_godementCanonicalObj_zero` | absent | — (aucun énoncé nommé chez Stacks ne dit que `f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche, autre contenu : `StalkHomotopy.lean:558` `quasiIso_godementAugmentation` (0FKS clause (3))) | la rangée de degré 0 des complexes canoniques, au niveau des préfaisceaux |
| `godementUnits_pullback` | absent | — (le pendant le plus proche : `Basic.lean:475` `godementAugmentation`, l'unité de Godement) | le **carré des unités** est un carré cartésien, sur les sections : sous `Mono (toGodement S.X₃)`, toute section de `S.X₂` dont l'unité est l'image d'une section de Godement de `S.X₁` se relève |
| `godementUnits_pullback_unique` | absent | — (idem) | l'unicité du relèvement — l'injectivité de `S.f` **sur les sections**, qui ne demande que la monicité de `f` |
| `godementUnits_pullback_res` | absent | — (idem) | la compatibilité du carré des unités avec la **restriction** à un ouvert plus petit : le couple (relèvement, unité) se restreint au couple attendu |
| `godementUnits_pullback_res_unique` | absent | — (idem) | l'unicité du relèvement restreint, parmi les sections qui vérifient la première équation |
| `isPullback_godementUnits` | absent | — (aucun énoncé nommé chez Stacks ne dit que le carré des unités est cartésien ; le pendant le plus proche : `Basic.lean:475` `godementAugmentation`, l'unité de Godement, et — côté préfaisceaux — `Cohomology/CechDerivedEffaceability/GodementResolution.lean:204` `mono_godUnit`, l'unité d'un préfaisceau de modules, qui est mono) | le **carré des unités global** : un `IsPullback` dans la catégorie des préfaisceaux de groupes abéliens, déduit de la bijection de fibre de la Partie 104 par la réflexion conjointe des limites par les évaluations |
| `mono_cokernelMap_godementUnits` | **couvert** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:84` `mono_cokernel_map_of_exact` (Tag 010H, clause « Moreover » mono) ; l'organe appliqué est `Abelian.mono_cokernel_map_of_isPullback` du Mathlib épinglé | forme générique en toute catégorie abélienne chez Stacks, **instanciée** ici sur l'échelle des unités : rangée haute `S` exacte, rangée basse `C⁰S` avec `T.f = godementMapHom S.f` mono par `godementMapHom_mono` (Partie 86), colonne droite `toGodement S.X₃` mono par `hsep`, carrés commutatifs par `toGodement_naturality` ; le carré cartésien de la Partie 106 est la route du lac, et la monicité y vient de `Abelian.mono_cokernel_map_of_isPullback` — le contenu est celui de Stacks, l'instance est celle du lac |
| `mono_godementCanonicalMap_one` | partiel | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:84` `mono_cokernel_map_of_exact` (la moitié mono de l'échelle des conoyaux, Tag 010H, instanciée au rang `mono_cokernelMap_godementUnits`) ; le transport par `C⁰` est le fait propre au lac `godementMapHom_mono` (`GodementMono.lean:97`, Partie 86) | la moitié **mono** de la suite exacte courte des étages au cran `1` — la flèche `C⁰(coker μ₁ → coker μ₂)` est injective — : composition de deux faits, la monicité de `coker μ₁ → coker μ₂` (instance du Tag 010H, rang `mono_cokernelMap_godementUnits`) puis son image `C⁰`, mono par `godementMapHom_mono` (`godementCanonicalMap_one` est un `rfl`) — le cran `1` que Stacks n'énonce pas (il obtient l'exactitude du complexe d'un seul faisceau par homotopie sur les tiges) |
| `godementUnitsSnakeInput` | partiel | `StacksFrontier/Algebra/Homology/ShortComplex/SnakeLemmaExactRows.lean:54` `snakeInputOfExactRows` (+ `:103` `snake_lemma_of_exact_rows`, Tag 010H « complete », Tag 07JW ; lus dans `AxiomMath/Stacks` au commit `0fda2261`) ; l'organe appliqué est `ShortComplex.SnakeInput` du Mathlib épinglé (`Algebra/Homology/ShortComplex/SnakeLemma.lean:64`), que le code de Stacks **enregistre comme le Tag 010H** (`StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean:9`, `add_to_stacks 010H`), avec son instance modèle `CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean:144` | la construction générique de l'entrée du serpent à partir de deux rangées exactes est nommée chez Stacks ; ici l'**instance concrète** sur le diagramme des unités — rangées `S` et `C⁰S`, verticale `μ₁ μ₂ μ₃`, colonnes de noyaux et de conoyaux lues terme à terme, avec les preuves de limite et de colimite des deux rangées de conoyaux |
| `epi_cokernelMap_godementUnits` | **couvert** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:113` `epi_cokernel_map_of_epi` (Tag 010H, clause « Moreover » épi) | forme générique en toute catégorie abélienne chez Stacks, **instanciée** ici sur l'échelle des unités, où `Epi (C⁰ g)` vient de la courte exactitude de l'image `C⁰S` (rangs 169-172) : le contenu est celui de Stacks, l'instance est celle du lac |
| `shortExact_cokernelMap_godementUnits` | **couvert** | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (Tag 010H, forme consommée par le Tag 08AG) ; monicité `:84` `mono_cokernel_map_of_exact` ; exactitude médiane `StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean:109` `Exact.exact_cokernelShortComplex` (Tag 08N6 (2)) | Stacks énonce la suite courte exacte des conoyaux d'une échelle de **suites courtes exactes** avec `γ` mono ; ici l'échelle des unités (`S` courte exacte, `C⁰S` courte exacte par les faits d'image `C⁰`, `μ₃` mono) : le contenu est celui de Stacks, l'instance est celle du lac. Le lac lit l'exactitude médiane par le serpent (`L₃_exact`), là où le fichier de Stacks évite de construire l'entrée du serpent (récurrence et raffinements) |
| `map_godementFunctor_cokernelMapUnits` | absent | — (aucun pendant : lecture de la définition) | la suite des étages au cran `1` **est** l'image par `C⁰` de la suite des conoyaux des unités — recalage `rfl` entre les notations des flèches d'étages et celles des flèches de conoyaux |
| `shortExact_godementCanonicalObj_one` | partiel | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (la moitié « suite des conoyaux », Tag 010H) ; aucun énoncé nommé de Stacks ne dit que l'image par `f_* f^*` d'une suite courte exacte est courte exacte degré par degré (rangs 149-162) | composition de deux faits : la suite des conoyaux des unités, courte exacte par le Tag 010H (instancié), puis son image `C⁰`, courte exacte par le fait propre au lac que `C⁰` préserve les suites courtes exactes (rang `0`, Partie 99) — le cran `1` que Stacks n'énonce pas |
| `shortExact_of_cokernelData_of_lift` | partiel | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (Tag 010H), lue dans `AxiomMath/Stacks` au commit `0fda2261` | la chasse générique dans `AddCommGrpCat` : courte exactitude des conoyaux sous **relèvement des cocycles**, la monicité étant une conclusion et non une hypothèse — la forme élémentaire du Tag 010H pour les groupes abéliens |
| `shortExact_stalk_cokernelMap_godementCanonicalD` | absent | — (aucun énoncé nommé chez Stacks sur les conoyaux des différentielles de la résolution canonique ; le pendant homotopique en tige : `Cohomology/GodementResolution/StalkHomotopy.lean:520/558`) | la suite des conoyaux des différentielles, courte exacte en tige, avec relèvement des cocycles par l'étage **précédent** |
| `map_godementFunctor_cokernelMap` | absent | — (aucun pendant : lecture de la définition) | la suite des étages au cran `n + 2` **est** l'image par `C⁰` de la suite des conoyaux des différentielles au degré `n` — recalage `rfl` |
| `shortExact_map_godementFunctor_of_stalk` | absent | — (aucun énoncé nommé chez Stacks ; pendant de cadre : `Modules/Exactness.lean:77` `exact_iff_stalkShortComplex_exact`, en faisceaux de modules) | `C⁰` transporte une suite courte exacte **tigue** en suite courte exacte de préfaisceaux, parce que `G(F)(U) = ∏_{x ∈ U} F_x` ne voit que les tiges |
| `shortExact_godementCanonicalObj` | partiel | `StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125` `shortExact_cokernelShortComplex` (la moitié « suite des conoyaux », Tag 010H) ; aucun énoncé nommé de Stacks ne dit que l'image par `f_* f^*` d'une suite courte exacte est courte exacte degré par degré (rangs 149-162) | **la cible hard, à tout degré `n`**, dans sa conclusion verbatim et **sans** l'hypothèse `hres` : récurrence forte sur trois étages, par la route en tige et le transport par `C⁰` |

**Décompte** : 8 couverts, 21 partiels, 52 absents — sur 81 énoncés publics.

**Relecture des trois derniers rangs (2026-12-06, commit `0fda2261`).** Les quatre
fichiers qui, dans tout le dépôt, nomment `godementComplex`,
`godementAugmentation` ou `godementComonad`, sont tous dans le périmètre lu ;
aucun ne contient `IsPullback`, `ShortExact` ni `cokernel`. Les quatre fichiers
hors de `Topology/Sheaves/` qui mêlent « godement » à `ShortExact` ou
`cokernel` sont des fichiers du complexe cotangent et de la descente —
résolutions d'une comonade ou d'une monade en algèbre commutative, sans
rapport avec le complexe de Godement d'un faisceau. La Partie 106 ne
reprend aucune preuve de Stacks : elle établit ce qui manque chez Stacks.

**Relecture des cinq rangs de la Partie 107 (2026-12-07, commit `0fda2261`).** Les
pendants de ces cinq rangs ont été relus dans le **code Lean du projet Stacks**
(`AxiomMath/Stacks`, commit `0fda2261`), non dans Mathlib :
`StacksFrontier/Algebra/Homology/ShortComplex/SnakeLemmaExactRows.lean` construit
l'entrée du serpent à partir de deux rangées exactes (`snakeInputOfExactRows`,
`snake_lemma_of_exact_rows`, Tag 010H) ;
`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean` porte
`mono_cokernel_map_of_exact`, `epi_cokernel_map_of_epi` et
`shortExact_cokernelShortComplex` (Tag 010H, forme consommée par le Tag 08AG) ;
`StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean` enregistre le serpent de
Mathlib comme le Tag 010H (`add_to_stacks`) et porte l'exactitude médiane du
complexe des conoyaux (Tag 08N6 (2)). Le premier classement de ces cinq rangs les
disait tous `absent` : la relecture à la source en corrige quatre — la moitié épi et
la suite courte exacte des conoyaux des unités sont des **instances** d'énoncés
nommés de Stacks (`couvert`), l'entrée du serpent et le cran `1` des étages en sont
des compositions (`partiel`) ; seul le recalage `rfl` reste sans pendant.


**Relecture des cinq rangs de la Partie 108 (2026-12-08, commit `0fda2261`).** Les
pendants de ces cinq rangs sont les mêmes fichiers que ceux de la Partie 107 :
`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean`
(`shortExact_cokernelShortComplex`, Tag 010H) pour la chasse des conoyaux et la
cible ; `Cohomology/GodementResolution/StalkHomotopy.lean:520/558` pour le pendant
homotopique en tige ; `Modules/Exactness.lean:77` pour le pendant de cadre de
l'exactitude tigue, en faisceaux de modules. Aucun énoncé nommé de Stacks ne donne
la courte exactitude degreewise des étages d'une suite courte exacte : Stacks
obtient l'exactitude du complexe d'un **seul** faisceau par homotopie sur les
tiges. Le rang `shortExact_map_godementFunctor_of_stalk` reste classé `absent` :
le pendant `exact_iff_stalkShortComplex_exact` porte sur les faisceaux de modules,
non sur le transport par `C⁰`.

**Relecture des deux rangs de l'angle mort (2026-12-25, commit `0fda2261`).** Les
deux rangs signalés en Partie 106 sont relus dans le **code Lean du projet Stacks**
(`AxiomMath/Stacks`, commit `0fda2261`), fichier
`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean` :
`mono_cokernel_map_of_exact` (ligne 84, Tag 010H) demande la rangée haute exacte,
`T.f` mono et `γ` mono, et conclut `Mono (cokernel.map α β f T.f comm₁.symm)`.
`mono_cokernelMap_godementUnits` en est l'**instance** sur l'échelle des unités
(`S` exacte, `T = C⁰S` avec `T.f = godementMapHom S.f` mono par `godementMapHom_mono`,
`γ = toGodement S.X₃` mono par `hsep`, carrés par `toGodement_naturality`) : il passe
`absent` → `couvert`, comme la moitié épi au rang 181.
`mono_godementCanonicalMap_one` est la **composition** de cette instance et du
transport `godementMapHom_mono` (`godementCanonicalMap_one` est un `rfl`) : il passe
`absent` → `partiel`, comme `shortExact_godementCanonicalObj_one` au rang 184.
Le décompte passe à 8 couverts, 21 partiels, 52 absents. Les autres rangs
antérieurs n'ont pas été relus ici.

**Écarts de cadre, énoncés.** Stacks travaille en **faisceaux de modules sur
un espace annelé** (`X : RingedSpace`,
`Cohomology/GodementResolution/Basic.lean:411` ;
`SheafOfModules (structureSheafRing X)`) ; le lac travaille en
**préfaisceaux de groupes abéliens** sur la topologie des ouverts. Les deux
« complexes de Godement » ne sont pas le même objet : chez Stacks, le
complexe `godementComplex` est le complexe de Moore de l'objet cosimplicial
de la comonade de Godement (`Cohomology/GodementResolution/Basic.lean:466`),
de terme de degré `n` l'itérée `(f_* f^*)^{n+1}`
(`Cohomology/GodementResolution/Basic.lean:482`) ; ici, chaque
différentielle est le **pas canonique** `godementStep` de la précédente. Les
clauses (3) et (5) du tag 0FKS portent sur le complexe augmenté **d'un seul
faisceau** : elles ne disent rien d'une suite exacte courte de faisceaux et
de ses images. Le verdict dit « couvert / partiel / absent » **avec cette
ligne** ; il ne dit pas « équivalent importable » — l'import de
`StacksFrontier` reste hors périmètre.

**Ce que Stacks n'énonce pas, mesuré.** Aucune ligne des 13 fichiers de
`Topology/Sheaves/` qui mentionnent Godement, ni des sept fichiers hors de
ce dossier, ne combine « godement » avec un épimorphisme, une suite exacte
courte ou un complexe court. Au niveau des énoncés, quatre blocs de
déclaration mélangent les deux vocabulaires ; lus un par un, aucun ne dit
que `C⁰` préserve les épimorphismes : `derivedδ_eq`
(`Cohomology/CechDerivedComparison/Assembled.lean:433`) identifie le
morphisme de raccordement du foncteur dérivé de Čech à celui de la catégorie
dérivée, pour un complexe court exact muni d'une résolution ; `mono_godUnit`
(`Cohomology/CechDerivedEffaceability/GodementResolution.lean:200`) dit que
l'unité `godUnit R M` du préfaisceau `god R M` est un monomorphisme ;
`hypotheses_godementRowAugmentation`
(`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:196`)
vérifie les hypothèses `Hypotheses` du complexe double de Godement d'un
complexe de faisceaux borné inférieurement, augmentation comprise ;
`augTrans_leftOp_app`
(`AlgebraicTopology/StandardResolution/Godement.lean:596`) est un lemme
`rfl` de la résolution standard augmentée d'une comonade. Trois lignes du
corpus écrivent la classe `Mono` : les deux instances `mono_godUnit`
(`Cohomology/CechDerivedEffaceability/GodementResolution.lean:200`,
`Cohomology/CechDerivedEffaceability/GodementAtFourUniverses.lean:230`) et
le lemme générique `rightDerivedPlus_deltaAxioms`
(`Cohomology/CechDerived/DerivedDeltaFunctor.lean:221`), qui énonce les
axiomes de δ-foncteur d'un foncteur dérivé droit — dont « `R⁰ F` préserve le
monomorphisme d'une suite exacte courte ». Sur 446 déclarations de
`Topology/Sheaves/` dont le nom contient `preserves`, six portent
`preservesEpimorphisms` dans leur nom, et aucune n'a pour foncteur
`f_* f^*` : `closedPushforward_preservesEpimorphisms`,
`sheafCompose_ulift_preservesEpimorphisms`,
`liftSheafOfModulesFunctor_preservesEpimorphisms`,
`preservesEpimorphisms_evaluation_of_subsingleton`,
`openClassifierSections_preservesEpimorphisms` et
`preservesEpimorphisms_globalSections_of_isProfiniteStacks`. Aucune des 446
ne nomme Godement. 69 déclarations de ce dossier nomment à la fois un
pullback et un pushforward ; 4 portent en plus `Exact`, `injective`,
`surjective` ou `mono` dans leur nom, et aucune ne nomme Godement. Hors de
ce dossier, les cinq déclarations dont le nom contient `preserves` portent
toutes un nom `preservesZeroMorphisms…`, dans
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean`
(`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:455`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:462`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:514`,
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:521`) : la
préservation du morphisme nul, jamais celle d'un épimorphisme. La
préservation des épimorphismes et des suites exactes courtes par `C⁰` est
donc classée « absent » : ce n'est pas une lacune de lecture.
-/

universe u

open CategoryTheory Category Limits TopCat TopologicalSpace Opposite

namespace Grothendieck

variable {X : TopCat.{u}}

/-- La chaîne des différentielles de la résolution canonique, comme suite de
flèches : le degré 0 est la différentielle `d⁰` de la Partie 89, et chaque
degré suivant est le **pas canonique** (Partie 89) de la flèche précédente —
`d^{n+1} = godementStep dⁿ`, chaque flèche passant par le conoyau de la
précédente.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:329` `resolutionComplex` ;
`Cohomology/GodementResolution/Basic.lean:429`
`godementSimplicial_left_obj`. Chez Stacks, le complexe est le complexe de
Moore (faces alternées) de l'objet cosimplicial de Godement et le terme de
degré `n` est l'itérée `(f_* f^*)^{n+1}`
(`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`) ;
ici la chaîne est une suite de flèches (`Arrow`) définie par récurrence sur
le degré, chaque flèche passant par le conoyau de la précédente
(`d^{n+1} = godementStep dⁿ`) -/
noncomputable def godementDChain (F : X.Presheaf AddCommGrpCat.{u}) :
    ℕ → Arrow (X.Presheaf AddCommGrpCat.{u})
  | 0 => Arrow.mk (godementCanonicalDZero F)
  | n + 1 => Arrow.mk (godementStep (godementDChain F n).hom)

/-- Le terme de degré `n` de la résolution canonique : le but de la flèche de
degré `n - 1`, c'est-à-dire `C⁰` du conoyau de la différentielle précédente.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`. Le
terme de degré `n` est l'itérée `(f_* f^*)^{n+1} F` chez Stacks ; ici c'est
`C⁰` du conoyau de la différentielle précédente — même contenu, autre route,
sans comonade ni espace annelé -/
noncomputable def godementCanonicalObj (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    X.Presheaf AddCommGrpCat.{u} :=
  (godementDChain F n).left

/-- La différentielle de degré `n` de la résolution canonique, du terme `n` au
terme `n + 1` — par construction le pas canonique de la différentielle de
degré `n - 1`.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:329` `resolutionComplex`. La
différentielle du complexe de Godement est chez Stacks une face alternée du
complexe de Moore ; ici c'est le **pas canonique** appliqué à la
différentielle précédente -/
noncomputable def godementCanonicalD (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    godementCanonicalObj F n ⟶ godementCanonicalObj F (n + 1) :=
  (godementDChain F n).hom

/-- L'étage de degré `0` de la résolution canonique est le préfaisceau de
Godement de `F` (lecture de la chaîne).

**Renvoi Stacks** — *absent* : aucun pendant — recalage `rfl` entre deux
notations du lac. Le lemme `rfl` qui identifie l'étage de degré 0 au
préfaisceau de Godement de `F` ; chez Stacks le terme de degré 0 n'est pas
défini par récurrence, l'égalité n'a pas d'objet -/
@[simp]
theorem godementCanonicalObj_zero (F : X.Presheaf AddCommGrpCat.{u}) :
    godementCanonicalObj F 0 = godementPresheaf F :=
  rfl

/-- L'étage de degré `n + 2` est `C⁰` du conoyau de la différentielle de
degré `n`.

**Renvoi Stacks** — *absent* : aucun pendant — recalage `rfl` entre deux
notations du lac. Le lemme `rfl` de la récurrence des termes ; l'itérée de
Stacks n'a pas d'égalité à recaler -/
theorem godementCanonicalObj_succ (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    godementCanonicalObj F (n + 2) =
      godementPresheaf (cokernel (godementCanonicalD F n)) :=
  rfl

/-- La différentielle de degré `0` de la chaîne est `d⁰` (Partie 89).

**Renvoi Stacks** — *absent* : aucun pendant — recalage `rfl` entre deux
notations du lac. Le recalage `rfl` entre la différentielle de la chaîne et
la notation `d⁰` de la Partie 89 ; Stacks n'a pas de double notation à
réconcilier -/
@[simp]
theorem godementCanonicalD_zero (F : X.Presheaf AddCommGrpCat.{u}) :
    godementCanonicalD F 0 = godementCanonicalDZero F :=
  rfl

/-- La différentielle de degré `1` de la chaîne est `d¹` (Partie 90).

**Renvoi Stacks** — *absent* : aucun pendant — recalage `rfl` entre deux
notations du lac. Le recalage `rfl` entre la différentielle de la chaîne et
la notation `d¹` de la Partie 90 ; Stacks n'a pas de double notation à
réconcilier -/
@[simp]
theorem godementCanonicalD_one (F : X.Presheaf AddCommGrpCat.{u}) :
    godementCanonicalD F 1 = godementCanonicalDOne F :=
  rfl

/-- La récurrence des différentielles : `d^{n+1}` est le pas canonique de
`dⁿ`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/StalkHomotopy.lean:155`
`godementSimplicial_δ`. La formule de récurrence
`d^{n+1} = godementStep dⁿ` ; chez Stacks les différentielles sont les faces
`δ` de l'objet cosimplicial, données d'un seul trait -/
@[simp]
theorem godementCanonicalD_succ (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    godementCanonicalD F (n + 1) = godementStep (godementCanonicalD F n) :=
  rfl

/-- **La null-composition à tout degré** : chaque différentielle composée avec
la suivante est nulle, par la null-composition du pas canonique (Partie 89)
appliquée à la différentielle de degré `n`. C'est ce qui fait de la suite des
pas canoniques un complexe — là où la suite des unités itérées de la Partie 87
échouait (témoin injectif).

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (la
null-composition est portée par le type `CochainComplex`). La
null-composition **prouvée** à chaque degré, pour la récurrence
`d^{n+1} = godementStep dⁿ` -/
theorem godementCanonicalD_comp_zero (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    godementCanonicalD F n ≫ godementCanonicalD F (n + 1) = 0 :=
  comp_godementStep_zero _

/-- Le début du complexe augmenté est un complexe : l'unité de Godement
composée avec la différentielle de degré 0 est nulle (réénoncé itératif de la
Partie 89).

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:337`
`resolutionAugmentationCondition` ;
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`. Chez
Stacks, la null-composition de l'augmentation avec `d⁰` est une condition
**posée** sur un objet cosimplicial augmenté quelconque d'endofoncteurs ;
ici elle est **prouvée** pour l'unité `μ = toGodement F`, sur des
préfaisceaux de groupes abéliens -/
theorem toGodement_comp_godementCanonicalD (F : X.Presheaf AddCommGrpCat.{u}) :
    toGodement F ≫ godementCanonicalD F 0 = 0 :=
  toGodement_comp_godementCanonicalDZero F

/-- **Le complexe de Godement canonique** : la résolution canonique assemblée
en objet `CochainComplex` indexé par `ℕ` — termes `C⁰` des conoyaux
successifs, différentielles données par la récursion
`d^{n+1} = godementStep dⁿ`, null-composition à tout degré.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` ;
`Cohomology/GodementResolution/Basic.lean:329` `resolutionComplex`.
L'assemblage en `CochainComplex` indexé par `ℕ`, au niveau **préfaisceau**
de groupes abéliens, sans espace annelé ni faisceau de modules — la forme
que les tranches suivantes consomment (tiges, flascuité) sans
faisceification -/
noncomputable def godementCanonicalComplex (F : X.Presheaf AddCommGrpCat.{u}) :
    CochainComplex (X.Presheaf AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (godementCanonicalObj F) (godementCanonicalD F)
    (godementCanonicalD_comp_zero F)

/-- Les termes du complexe assemblé sont ceux de la chaîne.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`.
L'interface `rfl` entre le complexe assemblé et la chaîne des termes ; chez
Stacks le terme est l'itérée, l'égalité n'a pas d'objet -/
theorem godementCanonicalComplex_X (F : X.Presheaf AddCommGrpCat.{u}) :
    (godementCanonicalComplex F).X = godementCanonicalObj F :=
  rfl

/-- L'étage de degré `0` du complexe assemblé est le préfaisceau de Godement
de `F`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`.
L'interface `rfl` qui identifie l'étage 0 du complexe assemblé au
préfaisceau de Godement de `F` -/
theorem godementCanonicalComplex_X_zero (F : X.Presheaf AddCommGrpCat.{u}) :
    (godementCanonicalComplex F).X 0 = godementPresheaf F :=
  rfl

/-- La différentielle du complexe assemblé en degré `n` est celle de la
chaîne.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`.
L'interface `rfl` qui identifie la différentielle du complexe assemblé à
celle de la chaîne -/
@[simp]
theorem godementCanonicalComplex_d (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    (godementCanonicalComplex F).d n (n + 1) = godementCanonicalD F n :=
  CochainComplex.of_d _ _ _

/-- La différentielle du complexe assemblé en degré `0` est `d⁰`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`.
L'interface `rfl` du degré 0 de l'assemblage -/
theorem godementCanonicalComplex_d_zero (F : X.Presheaf AddCommGrpCat.{u}) :
    (godementCanonicalComplex F).d 0 1 = godementCanonicalDZero F := by
  rw [godementCanonicalComplex_d, godementCanonicalD_zero]

/-- La différentielle du complexe assemblé en degré `1` est `d¹`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:482` `godementComplexEvalIso`.
L'interface `rfl` du degré 1 de l'assemblage -/
theorem godementCanonicalComplex_d_one (F : X.Presheaf AddCommGrpCat.{u}) :
    (godementCanonicalComplex F).d 1 2 = godementCanonicalDOne F := by
  rw [godementCanonicalComplex_d, godementCanonicalD_one]

/-- **Partie 93(b) — l'assemblage : le complexe canonique est exact en
chaque tige, à tout degré, sans aucune hypothèse de faisceau** : pour tout
`n`, la suite de tiges `CⁿFₓ₀ ⟶ C^{n+1}Fₓ₀ ⟶ C^{n+2}Fₓ₀` est exacte en
`C^{n+1}Fₓ₀`. La récurrence promise par la Partie 93(a) est le lemme
générique lui-même : chaque degré est `stalk_exact_godementStep` en
`f = dⁿ`, les deux motifs d'assemblage — `d^{n+1} = godementStep dⁿ`
(P89) et `C^{n+2} = C⁰(coker dⁿ)` (P92) — étant **définitionnels**
(`rfl`), aucune récurrence sur `n` n'est à écrire. Les degrés explicités
en 93(a) sont les instances `n = 0` du présent énoncé
(`stalk_exact_godementCanonicalDZero_godementCanonicalDOne`) et le degré
augmenté `Fₓ₀ ⟶ (C⁰F)ₓ₀ ⟶ (C¹F)ₓ₀` en `f = μ`
(`stalk_exact_toGodement_godementCanonicalDZero`). La lecture homologique —
l'acyclicité `Hⁿ(C⁰F) = 0` pour `n ≥ 1` — est livrée ci-dessous
(`isZero_stalk_homology_godementCanonicalComplex`).

**Renvoi Stacks** — *couvert* :
`Cohomology/GodementResolution/StalkHomotopy.lean:520`
`homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)) ;
`Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (clause (3)). Le degré `n` **isolé** — la
suite courte des images de `dⁿ` en tige est exacte — sans hypothèse de
faisceau, sur des préfaisceaux de groupes abéliens -/
theorem stalk_exact_godementCanonicalD (F : X.Presheaf AddCommGrpCat.{u})
    (x₀ : X) (n : ℕ) :
    (ShortComplex.mk
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
        (godementCanonicalD F n))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
        (godementCanonicalD F (n + 1)))
      (by rw [show ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
              (godementCanonicalD F n) ≫
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
              (godementCanonicalD F (n + 1))) =
            (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
              (godementCanonicalD F n ≫ godementCanonicalD F (n + 1)) from
              (Functor.map_comp _ _ _).symm,
        godementCanonicalD_comp_zero,
        Functor.map_zero])).Exact :=
  stalk_exact_godementStep (godementCanonicalD F n) x₀

/-- **Partie 93(b) — la lecture homologique : l'homologie du complexe
canonique est nulle en chaque tige, pour tout degré `n ≥ 1`** : pour tout
point `x₀`, `IsZero` de la tige en `x₀` de `Hⁿ(C⁰F)` — **sans aucune
hypothèse de faisceau**.

C'est la lecture homologique de `stalk_exact_godementCanonicalD`, en trois
gestes : le complexe court de tiges centré en `n` est exact (c'est ce
théorème en `n - 1`) ; une suite courte exacte a une homologie nulle
(`ShortComplex.exact_iff_isZero_homology`) ; et l'instance
`stalkFunctor_preservesHomology` (Partie 93(a), AB5) transporte ce `IsZero`
le long de l'isomorphisme canonique `ShortComplex.mapHomologyIso` :
l'homologie de la tige est la tige de l'homologie.

**Pourquoi les tiges et non le préfaisceau** : l'énoncé de [God58]
(II Th. 5.2.1) est `Hⁿ(C⁰F) = 0` dans la catégorie des faisceaux. Un
préfaisceau dont toutes les tiges sont nulles n'est pas nul en général
(non séparé) : la nullité en chaque tige est la forme inconditionnelle —
le corollaire « faisceau » (nullité de `Hⁿ` dans la catégorie des
faisceaux) est le front suivant.

Le degré `n = 0` est exclu : `H⁰(C⁰F) = ker d⁰` n'a aucune raison d'être
nul — l'exactitude en `C⁰F` est celle du complexe augmenté
`F ⟶ C⁰F ⟶ ⋯` (flèche entrante `μ`), déjà établie en chaque tige par
`stalk_exact_toGodement_godementCanonicalDZero` (Partie 93(a)).

**Renvoi Stacks** — *couvert* :
`Cohomology/GodementResolution/StalkHomotopy.lean:520`
`homotopyEquivalences_stalk_godementAugmentation` (0FKS clause (5)) ;
`Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (clause (3)). La lecture isolée `Hⁿ = 0`
degré par degré, dans la forme inconditionnelle que les tranches suivantes
réutilisent ; l'énoncé de Stacks porte sur le complexe augmenté d'un seul
faisceau -/
theorem isZero_stalk_homology_godementCanonicalComplex
    (F : X.Presheaf AddCommGrpCat.{u}) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).obj
      ((godementCanonicalComplex F).homology n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `ComplexShape.next`/`prev` sont choisis via `Exists.choose` : opaques en
  -- defeq, leurs équations se prouvent à la main (split sur le dite).
  have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := by
    unfold ComplexShape.prev
    split
    case isTrue h =>
      have h2 : h.choose + 1 = m + 1 := h.choose_spec
      omega
    case isFalse h =>
      exact (h (Exists.intro m rfl : ∃ j, (ComplexShape.up ℕ).Rel j (m + 1))).elim
  have hnext : (ComplexShape.up ℕ).next (m + 1) = m + 1 + 1 := by
    unfold ComplexShape.next
    split
    case isTrue h =>
      have h2 : m + 1 + 1 = h.choose := h.choose_spec
      exact h2.symm
    case isFalse h =>
      exact (h (Exists.intro (m + 1 + 1) rfl : ∃ j, (ComplexShape.up ℕ).Rel (m + 1) j)).elim
  -- Les différentielles de `sc'` sont les `d` exacts du complexe ; `simp only`
  -- (et non `rw`) réécrit `d` dans le champ autoParam `zero` dépendant :
  have hex : (((godementCanonicalComplex F).sc' m (m + 1) (m + 1 + 1)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).Exact := by
    show ((ShortComplex.mk ((godementCanonicalComplex F).d m (m + 1))
        ((godementCanonicalComplex F).d (m + 1) (m + 1 + 1))
        ((godementCanonicalComplex F).d_comp_d m (m + 1) (m + 1 + 1))).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).Exact
    simp only [godementCanonicalComplex_d]
    exact stalk_exact_godementCanonicalD F x₀ m
  have h0 : IsZero (((godementCanonicalComplex F).sc' m (m + 1) (m + 1 + 1)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).homology :=
    (ShortComplex.exact_iff_isZero_homology _).mp hex
  have h1 : IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).obj
      ((godementCanonicalComplex F).sc' m (m + 1) (m + 1 + 1)).homology) :=
    IsZero.of_iso h0 (((godementCanonicalComplex F).sc' m (m + 1) (m + 1 + 1)).mapHomologyIso
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).symm
  -- Raccord sc' ≅ sc (isoSc' + prev/next manuels) puis homologie du complexe
  -- (`homologyMapIso` est une fonction de namespace, pas une projection) :
  have e := (godementCanonicalComplex F).isoSc' (i := m) (j := m + 1) (k := m + 1 + 1)
    hprev hnext
  exact IsZero.of_iso h1
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).mapIso
      (ShortComplex.homologyMapIso e))

/-- **Partie 94 — flascuité de la tour canonique** : chaque étage du complexe
canonique de Godement est flasque, sans aucune hypothèse sur `F`. C'est
l'étape 1 de la lecture « résolution flasque » de [God58] II Th. 5.2.1 :
tous les étages sont des préfaisceaux de Godement (`C⁰F` en degré 0,
`C⁰(coker dⁿ)` en degré `n+1` via `godementStep`), et la flascuité
générique de `godementPresheaf` — `isFlasque_godementPresheaf`,
prolongement par zéro des familles de germes : une famille de germes sur
`V` se relève sur tout ouvert `U ⊇ V` en prolongeant par `0` hors de `V` —
transporte à la tour entière.

Les trois cas de la récursion `godementCanonicalObj` sont chacun
définitionnels : degré 0 (`godementCanonicalObj_zero` : l'étage est
`godementPresheaf F`), degré 1 (l'étage est `godementPresheaf (coker μ)`,
définition du chaînon `godementDChain` en 1), degré `n+2`
(`godementCanonicalObj_succ` : l'étage est `godementPresheaf (coker dⁿ)`).
L'assemblage est un tri-cas `exact` — aucune récurrence à écrire, la
flascuité de chaque étage est celle du préfaisceau de Godement qu'il est.

**Renvoi Stacks** — *couvert* :
`Cohomology/GodementResolution/Basic.lean:499` `isFlasque_godementComplex` ;
`Cohomology/GodementResolution/Basic.lean:276`
`isFlasque_iterate_modulePullbackPushforward` (0FKS : chaque terme est un
module flasque). La flascuité **étage par étage** au niveau préfaisceau
(`TopCat.Presheaf.IsFlasque`), pour la construction par pas canoniques, sans
faisceification. Voir la note de cadrage ci-dessous.

Note de cadrage (2026-10-18) : `TopCat.Presheaf.IsFlasque` existe bien dans
Mathlib (Topology/Sheaves/Flasque.lean) — l'addendum c.6242821964 sur #2159
le disait à tort « faisceau-only » ; le fichier porte les deux versions,
préfaisceau et faisceau. Le corollaire faisceau de [God58] II Th. 5.2.1
(nullité de `Hⁿ` dans la catégorie des faisceaux) reste derrière la
faisceification abélienne, absente de Mathlib au pin du lake :
`sheafify`/`sheafifyStalkIso` Type-valued seulement, `HasSheafify`/
`HasSheafCompose (forget A)` hypothèses sans instance pour
`(AddCommGrpCat, TopCat)`. La voie préfaisceau — acyclicité en tige
(Partie 93(b)), flascuité des étages (cette Partie) — avance sans elle ;
la résolution flasque (suite exacte longue, Partie 95+) consommera la
brique livrée ici. -/
theorem isFlasque_godementCanonicalComplex
    (F : X.Presheaf AddCommGrpCat.{u}) (n : ℕ) :
    ((godementCanonicalComplex F).X n).IsFlasque := by
  match n with
  | 0 => exact isFlasque_godementPresheaf F
  | 1 => exact isFlasque_godementPresheaf (cokernel (toGodement F))
  | (n + 2) => exact isFlasque_godementPresheaf (cokernel (godementCanonicalD F n))

/-! ### Partie 96 : la fonctorialité en `F` du complexe canonique

La Partie 92 a posé le complexe canonique comme **objet** ; la Partie 95
(cohomologie de Godement) a nommé la frontière manquante : l'action sur les
morphismes. Pour un morphisme de préfaisceaux `η : F ⟶ G`, on construit le
morphisme de complexes
`godementCanonicalComplexMap η : godementCanonicalComplex F ⟶ godementCanonicalComplex G`,
et l'on prouve qu'il respecte l'identité (Partie 96) et la composition
(Partie 97).

La difficulté n'est pas la commutation mais la **définition** : la flèche de
degré `n + 2` est `C⁰` d'une flèche de conoyaux `coker dⁿ_F ⟶ coker dⁿ_G`
construite par `cokernel.map`, qui exige **en donnée** la flèche verticale
droite — c'est-à-dire la flèche de degré `n + 1`, celle-là même que l'on est
en train de définir. La récurrence naïve est circulaire. On la brise en
portant l'**état complet du carré** : le morphisme de flèches
`godementDChain F n ⟶ godementDChain G n` dans la catégorie `Arrow`,
c'est-à-dire le couple des deux verticales `f n`, `f (n + 1)` **et** la
commutation du carré de degré `n` — le carré de degré `n + 1` s'en déduit
sans aucune autoréférence, la verticale droite devenant la verticale gauche
du suivant. Le lemme générique `godementStep_map` factorise le même calcul
pour le carré de base (l'unité, par `toGodement_naturality`) et pour chacun
des carrés itérés.

**Posé depuis la Partie 97** : la composition
(`godementCanonicalComplexMap_comp`) — la fonctorialité en `F` est
désormais complète (identité Partie 96, composition Partie 97).
**Non posé** — frontière nommée : la suite exacte longue (brique 3 de la
Partie 95), qui donnera la cohomologie de Godement. -/

/-- **La naturalité du pas canonique en le carré** : un carré commutatif de
préfaisceaux, de flèches horizontales `u` et `u'`, induit un carré commutatif
de pas canoniques — la verticale droite du carré de conoyaux étant
`cokernel.map`. Ce lemme générique couvre le carré de base de la
fonctorialité (`u` l'unité de Godement, verticales `α` et `C⁰α`,
commutation `toGodement_naturality`) et chacun des carrés itérés
(`u = dⁿ`, verticales `f n` et `f (n + 1)`).

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/StalkHomotopy.lean:155`
`godementSimplicial_δ` ;
`Cohomology/GodementResolution/StalkHomotopy.lean:165`
`godementSimplicial_σ`. La naturalité du pas canonique pour un **carré
commutatif quelconque** de préfaisceaux, obtenue par `cokernel.map` ; chez
Stacks elle vient de ce que les faces et les dégénérescences sont des
transformations naturelles de la comonade de Godement
(`Cohomology/GodementResolution/Basic.lean:416` `godementComonad`,
`Cohomology/GodementResolution/Basic.lean:422` `godementSimplicial`) -/
theorem godementStep_map {A B A' B' : X.Presheaf AddCommGrpCat.{u}}
    (u : A ⟶ B) (u' : A' ⟶ B') (α : A ⟶ A') (β : B ⟶ B') (w : u ≫ β = α ≫ u') :
    godementStep u ≫ godementMapHom (cokernel.map u u' α β w) = β ≫ godementStep u' := by
  have hzero : u ≫ (β ≫ cokernel.π u') = 0 := by
    rw [← Category.assoc, w, Category.assoc, cokernel.condition, comp_zero]
  have hπ : cokernel.π u ≫ cokernel.map u u' α β w = β ≫ cokernel.π u' :=
    cokernel.π_desc u (β ≫ cokernel.π u') hzero
  calc godementStep u ≫ godementMapHom (cokernel.map u u' α β w)
      = (cokernel.π u ≫ toGodement (cokernel u)) ≫
          godementMapHom (cokernel.map u u' α β w) := rfl
    _ = cokernel.π u ≫ (toGodement (cokernel u) ≫
          godementMapHom (cokernel.map u u' α β w)) := by rw [Category.assoc]
    _ = cokernel.π u ≫ (cokernel.map u u' α β w ≫ toGodement (cokernel u')) := by
          rw [toGodement_naturality]
    _ = (cokernel.π u ≫ cokernel.map u u' α β w) ≫ toGodement (cokernel u') := by
          rw [← Category.assoc]
    _ = (β ≫ cokernel.π u') ≫ toGodement (cokernel u') := by rw [hπ]
    _ = β ≫ godementStep u' := by rw [Category.assoc, godementStep]

/-- **Le carré identité du conoyau** : une flèche de conoyaux `cokernel.map`
dont les verticales sont des identités (à équation près) est l'identité.
Les équations `hα`, `hβ` sont substituées dans le témoin de commutation par
`subst`, ce qui évite toute réécriture dépendante dans le terme.

**Renvoi Stacks** — *absent* : aucun pendant — brique de la route par
conoyaux. Une brique de la route par conoyaux — l'identité du morphisme
induit sur le conoyau d'un carré identité, prouvée par `cokernel.map_id` ;
Stacks ne construit pas par conoyaux -/
theorem cokernel_map_self_id {A B : X.Presheaf AddCommGrpCat.{u}} (u : A ⟶ B)
    (α : A ⟶ A) (β : B ⟶ B) (w : u ≫ β = α ≫ u) (hα : α = 𝟙 A) (hβ : β = 𝟙 B) :
    cokernel.map u u α β w = 𝟙 (cokernel u) := by
  subst hα
  subst hβ
  exact cokernel.map_id u (𝟙 A) w

/-- **L'état de la récurrence fonctorielle** : le morphisme de flèches de
degré `n`, portant la verticale gauche `f n`, la verticale droite `f (n + 1)`
et la commutation du carré de degré `n`. La verticale droite du carré de
degré `n` est la verticale gauche du carré de degré `n + 1` : le successeur
s'obtient en passant au conoyau par `cokernel.map`, la nouvelle verticale
droite étant alors `C⁰` de la flèche de conoyaux — **sans autoréférence**,
la donnée du carré courant suffit à construire le suivant. Le carré de base
est le carré de l'unité (verticales `η` et `C⁰η`, commutation
`toGodement_naturality`).

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (l'action
sur les morphismes est portée par la structure de foncteur) ;
`Cohomology/GodementResolution/Basic.lean:518`
`exists_functorial_flasque_godementComplex`. L'action sur les flèches
**écrite** : un morphisme de `Arrow` à chaque degré, dont la récurrence
porte les deux verticales et leur commutation en donnée (sans autoréférence) -/
noncomputable def godementDChainMap (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G) :
    ∀ n, godementDChain F n ⟶ godementDChain G n
  | 0 =>
      Arrow.homMk (godementMapHom η)
        (godementMapHom (cokernel.map (toGodement F) (toGodement G) η (godementMapHom η)
            (toGodement_naturality η)))
        ((godementStep_map (toGodement F) (toGodement G) η (godementMapHom η)
            (toGodement_naturality η)).symm)
  | n + 1 =>
      Arrow.homMk (godementDChainMap F G η n).right
        (godementMapHom (cokernel.map (godementCanonicalD F n) (godementCanonicalD G n)
            (godementDChainMap F G η n).left (godementDChainMap F G η n).right
            (godementDChainMap F G η n).w.symm))
        ((godementStep_map (godementCanonicalD F n) (godementCanonicalD G n)
            (godementDChainMap F G η n).left (godementDChainMap F G η n).right
            (godementDChainMap F G η n).w.symm).symm)

/-- La verticale droite du morphisme de flèches de degré `0` est `C⁰` de la
flèche de conoyaux induite par `η` entre le conoyau de `toGodement F` et
celui de `toGodement G`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition
récursive. La verticale droite de l'action au degré 0, lue sur la
définition ; Stacks tient l'action de la structure de foncteur -/
theorem godementDChainMap_zero_right (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G) :
    (godementDChainMap F G η 0).right =
      godementMapHom (cokernel.map (toGodement F) (toGodement G) η (godementMapHom η)
        (toGodement_naturality η)) :=
  rfl

/-- La verticale droite du morphisme de flèches de degré `n + 1` est `C⁰` de
la flèche de conoyaux induite par les verticales du degré `n`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition
récursive. La verticale droite de l'action au degré `n + 1`, lue sur la
définition récursive -/
theorem godementDChainMap_succ_right (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) :
    (godementDChainMap F G η (n + 1)).right =
      godementMapHom (cokernel.map (godementCanonicalD F n) (godementCanonicalD G n)
        (godementDChainMap F G η n).left (godementDChainMap F G η n).right
        (godementDChainMap F G η n).w.symm) :=
  rfl

/-- **La flèche de degré `n` du morphisme de complexes canoniques** :
la composante gauche du morphisme de flèches de degré `n`.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (l'action
sur les morphismes est portée par la structure de foncteur). Le morphisme de
chaque terme, **défini explicitement** degré par degré par la récurrence, là
où Stacks le tient de la fonctorialité de l'itérée -/
noncomputable def godementCanonicalMap (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) : godementCanonicalObj F n ⟶ godementCanonicalObj G n :=
  (godementDChainMap F G η n).left

/-- La flèche canonique en degré `0` est `C⁰ η`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition. La
flèche de l'action au degré 0, lue sur la définition (`rfl`) -/
@[simp]
theorem godementCanonicalMap_zero (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G) :
    godementCanonicalMap F G η 0 = godementMapHom η :=
  rfl

/-- **La commutation du carré de degré `n`** : la flèche de degré `n` suivie
de la différentielle de `G` égale la différentielle de `F` suivie de la
flèche de degré `n + 1` — le carré porté par l'état de récurrence, dans
l'orientation qu'exige l'assemblage `CochainComplex.ofHom`.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (la
commutation avec la différentielle est portée par le type `CochainComplex`).
La commutation avec la différentielle **prouvée** degré par degré, pour la
définition explicite du lac -/
theorem godementCanonicalD_map (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) :
    godementCanonicalMap F G η n ≫ godementCanonicalD G n =
      godementCanonicalD F n ≫ godementCanonicalMap F G η (n + 1) :=
  (godementDChainMap F G η n).w

/-- **La flèche de conoyaux portée par le carré de degré `n`** (Partie 100) :
la flèche `coker dⁿ_F ⟶ coker dⁿ_G` induite par le carré commutatif du
morphisme de flèches de degré `n` — verticales `f n` (gauche) et `f (n + 1)`
(droite), commutation `(godementDChainMap F G η n).w`. C'est le maillon par
lequel la nullité des flèches d'étages doit se transporter de degré en
degré.

**Renvoi Stacks** — *absent* : aucun pendant — brique de la route par
conoyaux. Le morphisme induit sur les conoyaux des différentielles —
intermédiaire de la récurrence par pas canoniques, sans objet chez Stacks -/
noncomputable def godementCokernelMap (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) : cokernel (godementCanonicalD F n) ⟶ cokernel (godementCanonicalD G n) :=
  cokernel.map (godementCanonicalD F n) (godementCanonicalD G n)
    (godementDChainMap F G η n).left (godementDChainMap F G η n).right
    (godementDChainMap F G η n).w.symm

/-- **Récursion à deux temps, temps long** : la flèche de degré `n + 2` est
le `godementMapHom` de la flèche de conoyaux de degré `n` — la verticale
droite du carré de degré `n + 1` est `C⁰` de la flèche de conoyaux de degré
`n`, et la flèche de degré `n + 2` est cette verticale droite. Lecture `rfl`
de `godementDChainMap_succ_right` composée à la définition de
`godementCanonicalMap`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition. La
flèche de l'action au degré `n + 2`, lue sur la définition (`rfl`) -/
theorem godementCanonicalMap_succ_two (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) :
    godementCanonicalMap F G η (n + 2) =
      godementMapHom (godementCokernelMap F G η n) :=
  rfl

/-- **Récursion à deux temps, temps court** : la flèche de degré `1` est le
`godementMapHom` de la flèche de conoyaux de l'unité — le cran `0` de la
récursion de `godementDChainMap` porte la forme `μ` (l'unité, différentielle
de degré « -1 »), pas encore la forme `dⁿ`. Lecture `rfl` de
`godementDChainMap_zero_right`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition. La
flèche de l'action au degré 1, lue sur la définition -/
theorem godementCanonicalMap_one (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G) :
    godementCanonicalMap F G η 1 =
      godementMapHom (cokernel.map (toGodement F) (toGodement G) η (godementMapHom η)
        (toGodement_naturality η)) :=
  rfl

/-- **La fonctorialité en `F` du complexe canonique** : un morphisme de
préfaisceaux `η : F ⟶ G` induit un morphisme de complexes de cochaînes
`godementCanonicalComplex F ⟶ godementCanonicalComplex G` — flèche de degré
`n` la `godementCanonicalMap` ci-dessus, commutation celle de
`godementCanonicalD_map`. La frontière nommée par la Partie 95 est fermée :
la Partie 92 avait posé l'objet, le voici doté de son action sur les
morphismes [God58, Chap. II §4.1].

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` ;
`Cohomology/GodementResolution/Basic.lean:518`
`exists_functorial_flasque_godementComplex` (0FKS : le complexe fonctoriel à
termes flasques). Le morphisme de complexes **assemblé** à partir des
flèches de termes, en préfaisceaux de groupes abéliens -/
noncomputable def godementCanonicalComplexMap (F G : X.Presheaf AddCommGrpCat.{u})
    (η : F ⟶ G) :
    godementCanonicalComplex F ⟶ godementCanonicalComplex G :=
  CochainComplex.ofHom (fun n => (godementDChainMap F G η n).left)
    (fun n => by
      show godementCanonicalMap F G η n ≫ (godementCanonicalComplex G).d n (n + 1) =
        (godementCanonicalComplex F).d n (n + 1) ≫ godementCanonicalMap F G η (n + 1)
      rw [godementCanonicalComplex_d, godementCanonicalComplex_d]
      exact godementCanonicalD_map F G η n)

/-- La composante en degré `n` du morphisme de complexes est la flèche
canonique de degré `n`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition. La
composante en degré `n` du morphisme de complexes, lue sur l'assemblage
(`rfl`) -/
@[simp]
theorem godementCanonicalComplexMap_f (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) :
    (godementCanonicalComplexMap F G η).f n = godementCanonicalMap F G η n :=
  rfl

/-- **La fonctorialité respecte l'identité, flèche de degré par flèche de
degré** : la récurrence porte les deux verticales, et l'hypothèse
d'induction aussi — c'est elle qui permet d'appliquer le carré identité du
conoyau à chaque étage, sans réécriture dépendante dans le terme.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (l'identité
est portée par la structure de foncteur). La loi d'identité **prouvée** par
récurrence sur le degré, pour la définition explicite du lac -/
theorem godementCanonicalMap_id (F : X.Presheaf AddCommGrpCat.{u}) :
    ∀ n, godementCanonicalMap F F (𝟙 F) n = 𝟙 (godementCanonicalObj F n) := by
  intro n
  have key : ∀ m, (godementDChainMap F F (𝟙 F) m).left = 𝟙 (godementCanonicalObj F m) ∧
      (godementDChainMap F F (𝟙 F) m).right = 𝟙 (godementCanonicalObj F (m + 1)) := by
    intro m
    induction m with
    | zero =>
        refine ⟨godementMapHom_id F, ?_⟩
        rw [godementDChainMap_zero_right, congrArg godementMapHom
          (cokernel_map_self_id (toGodement F) (𝟙 F) (godementMapHom (𝟙 F))
            (toGodement_naturality (𝟙 F)) rfl (godementMapHom_id F)), godementMapHom_id]
        rfl
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [godementDChainMap_succ_right, congrArg godementMapHom
          (cokernel_map_self_id (godementCanonicalD F m) (godementDChainMap F F (𝟙 F) m).left
            (godementDChainMap F F (𝟙 F) m).right (godementDChainMap F F (𝟙 F) m).w.symm
            ih.1 ih.2), godementMapHom_id]
        rfl
  exact (key n).1

/-- **Le morphisme de complexes induit par l'identité est l'identité** :
composante par composante, `godementCanonicalComplexMap (𝟙 F) = 𝟙`.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (l'identité
est portée par la structure de foncteur). La loi d'identité au niveau des
complexes assemblés -/
theorem godementCanonicalComplexMap_id (F : X.Presheaf AddCommGrpCat.{u}) :
    godementCanonicalComplexMap F F (𝟙 F) = 𝟙 (godementCanonicalComplex F) := by
  ext n
  rw [godementCanonicalComplexMap_f, godementCanonicalMap_id, HomologicalComplex.id_f]
  rfl

/-! ### Partie 97 : la composition des morphismes de complexes canoniques

La seconde moitié de la fonctorialité en `F`, après l'identité (Partie
96) : le morphisme `godementCanonicalComplexMap` respecte la composition.
La preuve réutilise exactement l'architecture de `godementCanonicalMap_id`
— récurrence appariée portant les deux verticales du morphisme de flèches
`godementDChainMap` (l'hypothèse d'induction est le couple `.left` /
`.right`), le pas succ s'obtenant par le lemme générique `cokernel_map_comp`,
analogue exact du rôle de `cokernel_map_self_id` pour l'identité.

`cokernel_map_comp` est le lemme de composition des carrés de conoyaux :
deux carrés commutatifs empilés induisent le carré composé, et
`cokernel.map` du composé est le composé des `cokernel.map`. Comme pour
`cokernel_map_self_id`, les verticales composées `γ` et `δ` sont des
données munies de leurs équations de définition (`hγ`, `hδ`), substituées
par `subst` — c'est ce qui permet d'appliquer le lemme aux termes tels
qu'ils apparaissent dans le but, sans réécriture dépendante à travers les
témoins de commutation.

Avec `godementCanonicalComplexMap_id` (Partie 96), la fonctorialité en `F`
est complète : `F ↦ godementCanonicalComplex F`,
`η ↦ godementCanonicalComplexMap η` est un foncteur de
`X.Presheaf AddCommGrpCat` dans les complexes de cochaînes. Reste, pour
la cohomologie de Godement, la suite exacte longue (brique 3 de la
Partie 95).
-/

/-- **La composition des carrés de conoyaux** : deux carrés commutatifs
empilés — `(u, u', α, β)` de témoin `w1`, puis `(u', u'', α', β')` de
témoin `w2` — induisent le carré composé de verticales `γ = α ≫ α'` et
`δ = β ≫ β'`, et la flèche de conoyaux du composé est le composé des
flèches de conoyaux. Les verticales composées sont des **données**
accompagnées de leurs équations de définition `hγ`, `hδ` (schéma de
`cokernel_map_self_id` : la substitution évite toute réécriture
dépendante dans le terme).

**Renvoi Stacks** — *absent* : aucun pendant — brique de la route par
conoyaux. La composition des morphismes induits sur les conoyaux de deux
carrés composables, prouvée par la propriété universelle du conoyau
(`Cofork.IsColimit.hom_ext`) ; sans objet chez Stacks -/
theorem cokernel_map_comp {A B A' B' A'' B'' : X.Presheaf AddCommGrpCat.{u}}
    (u : A ⟶ B) (u' : A' ⟶ B') (u'' : A'' ⟶ B'')
    (α : A ⟶ A') (β : B ⟶ B') (α' : A' ⟶ A'') (β' : B' ⟶ B'')
    (γ : A ⟶ A'') (δ : B ⟶ B'')
    (w1 : u ≫ β = α ≫ u') (w2 : u' ≫ β' = α' ≫ u'')
    (hγ : γ = α ≫ α') (hδ : δ = β ≫ β') (w12 : u ≫ δ = γ ≫ u'') :
    cokernel.map u u'' γ δ w12 = cokernel.map u u' α β w1 ≫ cokernel.map u' u'' α' β' w2 := by
  subst hγ
  subst hδ
  have hπ1 : cokernel.π u ≫ cokernel.map u u' α β w1 = β ≫ cokernel.π u' :=
    cokernel.π_desc u (β ≫ cokernel.π u')
      (by rw [← Category.assoc, w1, Category.assoc, cokernel.condition, comp_zero])
  have hπ2 : cokernel.π u' ≫ cokernel.map u' u'' α' β' w2 = β' ≫ cokernel.π u'' :=
    cokernel.π_desc u' (β' ≫ cokernel.π u'')
      (by rw [← Category.assoc, w2, Category.assoc, cokernel.condition, comp_zero])
  have hπ12 : cokernel.π u ≫ cokernel.map u u'' (α ≫ α') (β ≫ β') w12 =
      (β ≫ β') ≫ cokernel.π u'' :=
    cokernel.π_desc u ((β ≫ β') ≫ cokernel.π u'')
      (by rw [← Category.assoc, w12, Category.assoc, cokernel.condition, comp_zero])
  -- Ext au niveau cokernel (le motif de `cokernel.map_desc` dans Mathlib) :
  -- deux flèches sortant de `cokernel u` sont égales dès que leurs composées
  -- avec `cokernel.π u` le sont — l'`ext` nu descendrait ici jusqu'aux
  -- éléments (catégorie concrète) et rendrait les réécritures morphisme-level
  -- de `hπ1`/`hπ2`/`hπ12` inapplicables.
  refine Cofork.IsColimit.hom_ext (cokernelIsCokernel u) ?_
  simp only [Cofork.π_ofπ]
  rw [hπ12, ← Category.assoc, hπ1, Category.assoc, Category.assoc, hπ2]

/-- **La composition des flèches du complexe canonique, degré par degré** :
l'action de `η ≫ θ` est le composé des actions — la récurrence appariée de
`godementCanonicalMap_id`, avec `cokernel_map_comp` dans le rôle que
`cokernel_map_self_id` tient pour l'identité : l'hypothèse d'induction
fournit les équations des deux verticales composées, le lemme générique
les substitue dans la flèche de conoyaux du carré composé.

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (la
composition est portée par la structure de foncteur). La loi de composition
**prouvée** degré par degré, la récurrence appariée de celle de l'identité -/
theorem godementCanonicalMap_comp (F G H : X.Presheaf AddCommGrpCat.{u})
    (η : F ⟶ G) (θ : G ⟶ H) :
    ∀ n, godementCanonicalMap F H (η ≫ θ) n =
      godementCanonicalMap F G η n ≫ godementCanonicalMap G H θ n := by
  intro n
  have key : ∀ m, (godementDChainMap F H (η ≫ θ) m).left =
      (godementDChainMap F G η m).left ≫ (godementDChainMap G H θ m).left ∧
      (godementDChainMap F H (η ≫ θ) m).right =
      (godementDChainMap F G η m).right ≫ (godementDChainMap G H θ m).right := by
    intro m
    induction m with
    | zero =>
        refine ⟨godementMapHom_comp η θ, ?_⟩
        rw [godementDChainMap_zero_right F H (η ≫ θ),
          godementDChainMap_zero_right F G η, godementDChainMap_zero_right G H θ,
          congrArg godementMapHom (cokernel_map_comp (toGodement F) (toGodement G)
            (toGodement H) η (godementMapHom η) θ (godementMapHom θ) (η ≫ θ)
            (godementMapHom (η ≫ θ)) (toGodement_naturality η)
            (toGodement_naturality θ) rfl (godementMapHom_comp η θ)
            (toGodement_naturality (η ≫ θ)))]
        exact godementMapHom_comp _ _
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [godementDChainMap_succ_right F H (η ≫ θ) m,
          godementDChainMap_succ_right F G η m, godementDChainMap_succ_right G H θ m,
          congrArg godementMapHom (cokernel_map_comp (godementCanonicalD F m)
            (godementCanonicalD G m) (godementCanonicalD H m)
            (godementDChainMap F G η m).left (godementDChainMap F G η m).right
            (godementDChainMap G H θ m).left (godementDChainMap G H θ m).right
            (godementDChainMap F H (η ≫ θ) m).left (godementDChainMap F H (η ≫ θ) m).right
            (godementDChainMap F G η m).w.symm (godementDChainMap G H θ m).w.symm
            ih.1 ih.2 (godementDChainMap F H (η ≫ θ) m).w.symm)]
        exact godementMapHom_comp _ _
  exact (key n).1

/-- **Le morphisme de complexes respecte la composition** : la fonctorialité
en `F` de la résolution canonique est complète — avec
`godementCanonicalComplexMap_id` (Partie 96), `F ↦ godementCanonicalComplex F`,
`η ↦ godementCanonicalComplexMap η` est un foncteur de
`X.Presheaf AddCommGrpCat` dans les complexes de cochaînes. Reste, pour la
cohomologie de Godement, la suite exacte longue (brique 3 de la Partie
95).

**Renvoi Stacks** — *partiel* :
`Cohomology/GodementResolution/Basic.lean:466` `godementComplex` (la
composition est portée par la structure de foncteur). La loi de composition
au niveau des complexes assemblés -/
theorem godementCanonicalComplexMap_comp (F G H : X.Presheaf AddCommGrpCat.{u})
    (η : F ⟶ G) (θ : G ⟶ H) :
    godementCanonicalComplexMap F H (η ≫ θ) =
      godementCanonicalComplexMap F G η ≫ godementCanonicalComplexMap G H θ := by
  ext n
  rw [godementCanonicalComplexMap_f, HomologicalComplex.comp_f,
    godementCanonicalComplexMap_f, godementCanonicalComplexMap_f,
    godementCanonicalMap_comp F G H η θ n]
  rfl

/-!
### Partie 98 — l'exactitude de `C⁰` : épi, exactitude, courte exactitude en chaque ouvert

La Partie 86 avait refermé la face mono (`godementMapHom_mono` +
`godementFunctor_preservesMonomorphisms`) ; la Partie 93 avait établi le
transport pour le foncteur tige. Cette Partie referme les faces restantes
pour `C⁰` lui-même : un épi reste un épi, une suite exacte reste exacte, une
suite exacte courte reste courte exacte — **évaluée en chaque ouvert `U`**,
qui est la forme consommée par la tranche 2 (SES degreewise des complexes
canoniques) et la Partie 99 (suite exacte longue).

La preuve est le **relèvement point par point dans les tiges** : une section de
Godement est une famille de germes, chaque propriété se teste composante par
composante — surjectivité via `epi_stalkFunctor_map_of_epi` (P93, adjonction
tige ⊣ gratte-ciel), exactitude via `stalkFunctor_map_exact` (P93). Rien ici
ne dépend de la faisceification abélienne : tout est déjà vrai au niveau des
préfaisceaux de sections discontinues. Au passage, l'instance
`godementFunctor_preservesZeroMorphisms` débloque `ShortComplex.map
godementFunctor` (tranche 2).

La **frontière nommée** reste la SES degreewise des complexes canoniques
eux-mêmes (`ShortExact` de complexes, pas de préfaisceaux en un ouvert) : elle
exige le relèvement flasque (`epi_of_shortExact_of_isFlasqueSieves`, Partie 82)
ou l'échelle de séparabilité — c'est la tranche 2, pour la Partie 99.
-/

/-- `C⁰` envoie le morphisme nul sur le morphisme nul : point par point, le
foncteur tige est additif (instance `Presheaf.stalkFunctor.Additive`).

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex`. La forme **appliquée** — sur une
section, en un ouvert, par le foncteur tige ; Stacks énonce la préservation
des morphismes nuls pour le foncteur complexe de Godement, sans la couche
des sections -/
theorem godementHomApp_zero_mor {F G : X.Presheaf AddCommGrpCat.{u}}
    (U : Opens X) (s : godementSection F U) :
    godementHomApp (0 : F ⟶ G) U s = 0 := by
  funext x
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map (0 : F ⟶ G)
      (s x) = (0 : godementSection G U) x
  rw [CategoryTheory.Functor.map_zero]
  rfl

/-- **`C⁰` préserve les morphismes nuls** — le prérequis pour que
`ShortComplex.map godementFunctor` ait un sens (tranche 2).

**Renvoi Stacks** — *couvert* :
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex` (hors de `Topology/Sheaves/`). Le
degré 0 seul, isolé, sur des préfaisceaux de groupes abéliens -/
theorem godementMapHom_zero {F G : X.Presheaf AddCommGrpCat.{u}} :
    godementMapHom (0 : F ⟶ G) = 0 := by
  ext U s
  funext x
  exact congrFun (godementHomApp_zero_mor U s) x

/-- `C⁰` préserve les morphismes nuls (instance de foncteur).

**Renvoi Stacks** — *couvert* :
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex` (hors de `Topology/Sheaves/`).
L'instance pour le seul foncteur `C⁰` (degré 0), sans hypothèse de faisceau -/
instance godementFunctor_preservesZeroMorphisms :
    (godementFunctor (X := X)).PreservesZeroMorphisms where
  map_zero _ _ := godementMapHom_zero

/-- **Surjectivité point par point** : si `φ` est épi, l'action de `C⁰φ` sur les
sections est surjective en chaque ouvert — chaque composante est surjective sur
la tige (`epi_stalkFunctor_map_of_epi`, P93), et une préimage par composante
est une section de Godement : c'est exactement la liberté du produit.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les épimorphismes ; le pendant le plus proche, autre
contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation`. La surjectivité **sur les sections** :
chaque composante est surjective sur la tige et une préimage par composante
est une section de Godement — la liberté du produit des germes -/
theorem godementHomApp_surjective_of_epi {F G : X.Presheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G) [Epi φ] (U : Opens X) :
    Function.Surjective (godementHomApp φ U) := by
  intro t
  choose s hs using fun x : U =>
    ((AddCommGrpCat.epi_iff_surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map φ)).mp
      (epi_stalkFunctor_map_of_epi φ (x : X))) (t x)
  exact ⟨s, funext hs⟩

/-- **`C⁰` préserve les épimorphismes** : composante par composante dans les
ouverts, via `NatTrans.epi_iff_epi_app`.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les épimorphismes ; le pendant le plus proche, autre
contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation`. La montée catégorielle : `C⁰ φ` est un
épimorphisme pour tout épimorphisme `φ` de préfaisceaux -/
theorem epi_godementMapHom_of_epi {F G : X.Presheaf AddCommGrpCat.{u}}
    (φ : F ⟶ G) [Epi φ] : Epi (godementMapHom φ) :=
  (NatTrans.epi_iff_epi_app _).mpr fun U =>
    (AddCommGrpCat.epi_iff_surjective _).mpr
      (godementHomApp_surjective_of_epi φ U.unop)

/-- Le composant en un ouvert de `C⁰(S.f) ≫ C⁰(S.g)` est nul : fonctorialité +
nullité de `S.f ≫ S.g`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex`. La null-composition de l'image
`C⁰` d'un complexe court, **lue sur les sections** — conséquence de la
préservation des morphismes nuls et de la composition, que Stacks n'écrit
pas à ce niveau -/
theorem comp_app_godementMapHom {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (U : Opens X) :
    (godementMapHom S.f).app (op U) ≫ (godementMapHom S.g).app (op U) = 0 := by
  rw [← NatTrans.comp_app, ← godementMapHom_comp, S.zero, godementMapHom_zero]
  simp

/-- **Exactitude de `C⁰` en chaque ouvert, forme elementwise** : si `F₁ → F₂ → F₃`
est exacte, toute section de Godement de `F₂` annulée par `C⁰g` se relève en une
section de Godement de `F₁` — germe par germe, via `stalkFunctor_map_exact`
(P93) et un choix de préimages composante par composante.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve l'exactitude à travers un complexe court ; le pendant le
plus proche, autre contenu :
`Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation`. L'exactitude de l'image `C⁰` d'un complexe
court de préfaisceaux, **sur les sections** : toute section dont l'image
s'annule admet une préimage -/
theorem exact_godementHomApp {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.Exact) (U : Opens X) (y : godementSection S.X₂ U)
    (hy : godementHomApp S.g U y = 0) :
    ∃ x : godementSection S.X₁ U, godementHomApp S.f U x = y := by
  have hyx : ∀ x : U, (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
      (y x) = 0 := fun x => congrFun hy x
  choose t ht using fun x : U =>
    ((S.map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X))).ab_exact_iff).mp
      (stalkFunctor_map_exact hS (x : X)) (y x) (hyx x)
  exact ⟨t, funext ht⟩

/-- **L'exactitude se transporte en chaque ouvert** : si `F₁ → F₂ → F₃` est
exacte, la suite de groupes abéliens `C⁰F₁(U) → C⁰F₂(U) → C⁰F₃(U)` est exacte.
C'est la forme évaluée que consomment la tranche 2 (SES degreewise) et la
Partie 99 (LES).

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve l'exactitude à travers un complexe court ; le pendant le
plus proche, autre contenu :
`Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation`. La même exactitude, en complexe court de
groupes abéliens évalué en un ouvert -/
theorem exact_app_godementMapHom {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.Exact) (U : Opens X) :
    (ShortComplex.mk ((godementMapHom S.f).app (op U)) ((godementMapHom S.g).app (op U))
      (comp_app_godementMapHom U)).Exact := by
  refine (ShortComplex.ab_exact_iff _).mpr ?_
  intro y hy
  exact exact_godementHomApp hS U y hy

/-- **La suite exacte courte reste courte exacte en chaque ouvert** : `C⁰`
préserve les courtes exactes, évalué en chaque ouvert — le mono vient de la
Partie 86 (`godementMapHom_mono`), l'épi et l'exactitude de cette Partie.
Tranche 1 de la brique 3 de la Partie 95 — la tranche 2 (SES degreewise des
complexes canoniques, qui exige le relèvement flasque) et la Partie 99
(assemblage de la LES) la consommeront.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve l'exactitude à travers un complexe court ; le pendant le
plus proche, autre contenu :
`Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation`. La suite courte exacte des sections de
l'image `C⁰`, en un ouvert -/
theorem shortExact_app_godementMapHom {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : Opens X) :
    (ShortComplex.mk ((godementMapHom S.f).app (op U)) ((godementMapHom S.g).app (op U))
      (comp_app_godementMapHom U)).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  exact ShortComplex.ShortExact.mk' (exact_app_godementMapHom hS.exact U)
    ((NatTrans.mono_iff_mono_app _).mp (godementMapHom_mono S.f) (op U))
    ((NatTrans.epi_iff_epi_app _).mp (epi_godementMapHom_of_epi S.g) (op U))

/-!
### Partie 99 — le pont d'exactitude composante par composante ; rang 0 : `C⁰` préserve les SES

Mathlib (au pin) ne fournit pas le pont « un short complexe de préfaisceaux est
exact si et seulement si sa suite de groupes abéliens évaluée en chaque ouvert
est exacte » : l'évaluation n'est pas fidèle (elle ne voit pas les autres
ouverts), donc aucun argument de réflexion ne s'applique. Le pont se construit
par **homologie**, sans transporter un diagramme à l'intérieur d'un `limit.π` :
`S.Exact ↔ IsZero S.homology`, puis `mapHomologyIso` identifie l'homologie de
`S.map (eval U)` à l'évaluation de `S.homology` (l'évaluation préserve les
(co)limites finies), et `Functor.isZero_iff` teste la nullité objet par objet.
`IsZero.of_iso` transporte la nullité dans les deux sens, sans réécriture
dépendante de `parallelPair`.

Ce pont est la **fondation rang 0** de l'itération : une SES de préfaisceaux
`S` donne une SES `S.map godementFunctor` — pas seulement ouvert par ouvert
(Partie 98), mais au niveau des transformations naturelles. Le mono est la
Partie 86, l'épi et l'exactitude pointwise la Partie 98.

La **frontière nommée** reste le rang `n + 1` : les étages du complexe
canonique sont `C^{n+2} = C⁰(coker dⁿ)` (P92), donc l'itération exige la SES
des conoyaux, dont le connecteur serpent `δ = -kernel.ι ≫ cokernel.π`
(`kernelCokernelCompSequence`) doit s'annuler — relèvement flasque (Partie 82)
ou échelle de séparabilité. C'est la tranche suivante.
-/

/-- Le composant en un ouvert d'une composition nulle de transformations
naturelles est nul : le champ `zero` du short complexe, évalué.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks sur
l'évaluation d'un complexe court de préfaisceaux en un ouvert. L'évaluation
en un ouvert d'un complexe court de préfaisceaux est un complexe court :
brique de calcul du lac -/
theorem shortComplex_app_zero {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (U : Opens X) :
    S.f.app (op U) ≫ S.g.app (op U) = 0 := by
  have h : (S.f ≫ S.g).app (op U) = 0 := by rw [S.zero]; simp
  rwa [NatTrans.comp_app] at h

/-- **Le `parallelPair` du noyau s'évalue composante par composante** :
`parallelPair g 0` suivi de l'évaluation en `U` est le `parallelPair` de la
composante et de zéro. Pont de transport entre (co)limites de préfaisceaux et
(co)limites de groupes : sans lui, le foncteur indexé côté foncteurs
(`parallelPair g 0 ⋙ évaluation`) et le `parallelPair` côté groupes
(`parallelPair (g.app _) 0`) ne sont même pas le même foncteur au sens
syntaxique, et les `limit.π` des deux mondes ne s'apparient pas. La preuve
est un `Functor.ext` : les trois morphismes de l'index (`left`, `right`,
`id`) se vérifient par réduction définitionnelle.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. L'évaluation en un ouvert de la paire
parallèle `(g, 0)` : brique de transport des limites, sans énoncé
correspondant chez Stacks -/
theorem parallelPair_comp_zero_eval {F G : X.Presheaf AddCommGrpCat.{u}} (g : F ⟶ G)
    (U : Opens X) :
    parallelPair g 0 ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) =
      parallelPair (g.app (op U)) 0 := by
  fapply CategoryTheory.Functor.ext
  · intro j
    cases j <;> rfl
  · intro a b f
    cases f
    · rfl
    · rfl
    · simp
      rfl

/-- **Le `parallelPair` du conoyau s'évalue composante par composante** : le
jumeau du lemme précédent pour la forme `parallelPair 0 f` du conoyau.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. L'évaluation en un ouvert de la paire
parallèle `(0, f)` : la même brique, pour l'autre orientation -/
theorem parallelPair_zero_comp_eval {F G : X.Presheaf AddCommGrpCat.{u}} (f : F ⟶ G)
    (U : Opens X) :
    parallelPair 0 f ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) =
      parallelPair 0 (f.app (op U)) := by
  fapply CategoryTheory.Functor.ext
  · intro j
    cases j <;> rfl
  · intro a b f
    cases f
    · rfl
    · rfl
    · simp
      rfl

/-- **Le composant en `U` du `kernel.ι` de la catégorie de foncteurs** : le
`limit.π` du foncteur évalué, l'isomorphisme `limitObjIsoLimitCompEvaluation`
étant consommé côté gauche. Brique Mathlib (`FunctorCategory`) reposée ici
avec le `parallelPair g 0` du noyau, pour l'interface de cette Partie.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. L'injection du noyau, transportée par
l'isomorphisme `limitObjIsoLimitCompEvaluation` : brique de calcul -/
theorem kernel_ι_app {F G : X.Presheaf AddCommGrpCat.{u}} (g : F ⟶ G) (U : Opens X) :
    (limitObjIsoLimitCompEvaluation (parallelPair g 0) (op U)).hom ≫
      limit.π (parallelPair g 0 ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U))
        WalkingParallelPair.zero =
      (limit.π (parallelPair g 0) WalkingParallelPair.zero).app (op U) :=
  limitObjIsoLimitCompEvaluation_hom_π (parallelPair g 0) WalkingParallelPair.zero (op U)

/-- **Le composant en `U` du `cokernel.π` de la catégorie de foncteurs** : le
`colimit.ι` du foncteur évalué, l'isomorphisme
`colimitObjIsoColimitCompEvaluation` étant consommé côté droit.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. La projection du conoyau de la paire `(0, f)`,
transportée par `colimitObjIsoColimitCompEvaluation` : brique de calcul -/
theorem cokernel_π_app {F G : X.Presheaf AddCommGrpCat.{u}} (f : F ⟶ G) (U : Opens X) :
    (colimit.ι (parallelPair 0 f) WalkingParallelPair.one).app (op U) ≫
      (colimitObjIsoColimitCompEvaluation (parallelPair 0 f) (op U)).hom =
        colimit.ι (parallelPair 0 f ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U))
          WalkingParallelPair.one :=
  colimitObjIsoColimitCompEvaluation_ι_app_hom (parallelPair 0 f) WalkingParallelPair.one (op U)

/-- **Le composant en `U` du `cokernel.π`, forme `parallelPair f 0`** : jumeau
f-first du précédent — la forme sous laquelle `cokernel.π` se déplie
réellement (`cokernel.π f = coequalizer.π f 0 = colimit.ι (parallelPair f 0)
one`, par `rfl` au pin Mathlib), utilisée quand le but vit déjà côté
catégorie de foncteurs.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. La projection du conoyau de la paire
`(f, 0)` : la même brique, pour l'autre orientation -/
theorem cokernel_π_app' {F G : X.Presheaf AddCommGrpCat.{u}} (f : F ⟶ G) (U : Opens X) :
    (colimit.ι (parallelPair f 0) WalkingParallelPair.one).app (op U) ≫
      (colimitObjIsoColimitCompEvaluation (parallelPair f 0) (op U)).hom =
        colimit.ι (parallelPair f 0 ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U))
          WalkingParallelPair.one :=
  colimitObjIsoColimitCompEvaluation_ι_app_hom (parallelPair f 0) WalkingParallelPair.one (op U)

/-- **Le pont d'exactitude composante par composante** : un short complexe de
préfaisceaux de groupes abéliens sur `X` est exact si et seulement si sa suite
de groupes abéliens évaluée en chaque ouvert est exacte.

Preuve par l'homologie : `S.Exact ↔ IsZero S.homology`
(`ShortComplex.exact_iff_isZero_homology`), l'homologie se calcule composante
par composante (`S.map (eval U)` a pour homologie `(eval U).obj S.homology`
via `mapHomologyIso`, l'évaluation préservant limites et colimites finies), et
un foncteur est nul ssi il l'est en chaque objet (`Functor.isZero_iff`). On
évite ainsi tout transport de diagramme (le `rw` d'un `parallelPair` à
l'intérieur d'un `limit.π` casse le motive dépendant).

**Renvoi Stacks** — *partiel* :
`Cohomology/MayerVietoris/ColimitDescent.lean:71`
`shortComplex_exact_of_pointwise` ;
`Cohomology/MayerVietoris/ColimitDescent.lean:64`
`jointlyFaithful_evaluation`. L'**équivalence** entre l'exactitude et
l'exactitude en chaque ouvert, pour un complexe court de préfaisceaux de
groupes abéliens — Stacks énonce le sens suffisant, déduit de la même
équivalence générique des foncteurs d'évaluation -/
theorem shortComplex_exact_iff_app {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    [S.HasHomology] :
    S.Exact ↔ ∀ U : Opens X,
      (ShortComplex.mk (S.f.app (op U)) (S.g.app (op U)) (shortComplex_app_zero U)).Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  constructor
  · intro h U
    rw [ShortComplex.exact_iff_isZero_homology]
    haveI hz : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_evaluation_obj (op U)
    haveI hh : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).PreservesHomology :=
      @CategoryTheory.Functor.preservesHomologyOfExact _ _ _ _ _ _ _ hz
        (by infer_instance) (by infer_instance)
    have hU : IsZero (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).obj S.homology) :=
      h.obj (op U)
    have e := @ShortComplex.mapHomologyIso _ _ _ _ _ _ S
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) hz inferInstance
      (ShortComplex.hasHomology_of_preserves S _) (CategoryTheory.Functor.PreservesHomology.preservesLeftHomologyOf _ S)
    exact hU.of_iso e
  · intro h
    rw [Functor.isZero_iff]
    intro U
    haveI hz : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_evaluation_obj U
    haveI hh : ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).PreservesHomology :=
      @CategoryTheory.Functor.preservesHomologyOfExact _ _ _ _ _ _ _ hz
        (by infer_instance) (by infer_instance)
    have e := @ShortComplex.mapHomologyIso _ _ _ _ _ _ S
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U) hz inferInstance
      (ShortComplex.hasHomology_of_preserves S _) (CategoryTheory.Functor.PreservesHomology.preservesLeftHomologyOf _ S)
    have hU : IsZero (ShortComplex.mk (S.f.app U) (S.g.app U)
        (shortComplex_app_zero U.unop)).homology :=
      (ShortComplex.exact_iff_isZero_homology _).1 (h U.unop)
    exact hU.of_iso e.symm

/-- **Lemme (a), rang 0 : `C⁰` préserve les suites exactes courtes** de
préfaisceaux de groupes abéliens — pas seulement ouvert par ouvert (Partie
98), mais au niveau des transformations naturelles : une SES `S` donne une SES
`S.map godementFunctor`. Le mono est la Partie 86 (`godementMapHom_mono`),
l'épi (`epi_godementMapHom_of_epi`) et l'exactitude pointwise (`exact_app_`
`godementMapHom`) la Partie 98, l'assemblage par le pont
`shortComplex_exact_iff_app` de cette Partie. C'est la fondation rang 0 de
l'itération ; le rang `n + 1` (étages `C^{n+2} = C⁰(coker dⁿ)`, P92) exige en
plus l'annulation du connecteur serpent — relèvement flasque (P82) ou échelle
de séparabilité, tranche suivante.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche,
autre contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (0FKS clause (3)). La suite courte exacte
image par `ShortComplex.map godementFunctor`, au niveau des préfaisceaux -/
theorem shortExact_map_godementFunctor {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) : (S.map godementFunctor).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  exact ShortComplex.ShortExact.mk' (shortComplex_exact_iff_app.mpr
    fun U => exact_app_godementMapHom hS.exact U)
    (godementMapHom_mono S.f) (epi_godementMapHom_of_epi S.g)

/-!
### Partie 100 — rang `n + 1` : la SES des conoyaux, l'échelle de séparabilité

Le rang 0 (`shortExact_map_godementFunctor`) itère `C⁰` : les étages sont
`C^{n+2} = C⁰(coker dⁿ)` (P92), donc le cran `n + 1` exige la SES des
conoyaux `0 → coker dⁿ_A → coker dⁿ_B → coker dⁿ_C → 0`, dont le connecteur
serpent `δ : ker dⁿ_C → coker dⁿ_A` doit s'annuler.

**Le point mathématique** (frontière nommée depuis la Partie 99) : l'amorçage
n'est PAS gratuit, et c'est lui qui fixe l'hypothèse de l'énoncé. Pour
`n ≥ 1`, l'annulation de `δ` suit de l'exactitude de la résolution canonique
du terme droit (`ker dⁿ = im d^{n-1}`) : un cocycle de `C` remonte d'un
degré par l'épi de la SES au cran `n - 1`, le relevé composé par `dⁿ` est
nul, et le représentant du connecteur s'annule — l'argument est purement
abélien. Pour `n = 0`, il faut `ker d⁰_{X₃} = 0`, c'est-à-dire la
**séparéité du terme droit** : un préfaisceau non séparé porte des sections
à tiges nulles qui font vivre `δ`, et l'itération générale est une **échelle
de séparabilité** — amortie par `Mono (toGodement S.X₃)` (le « séparé » au
sens Godement : les tiges séparent les sections ; `IsSheaf` l'entraîne par
`mono_toGodement_of_isSheaf`, Partie 93), poursuivie par l'exactitude
inconditionnelle de la résolution (hypothèse `hres`, disponible depuis la
Partie 93 côté tiges). Mathlib au pin du lake ne déclare aucune classe
`TopCat.Presheaf.IsSeparated` : `Mono toGodement` en est la formulation
définitionnelle.

L'organe d'exécution est le lemme du serpent de Mathlib
(`Mathlib.Algebra.Homology.ShortComplex.SnakeLemma`, vérifié présent au pin
du lake) : une instance `SnakeInput (X.Presheaf AddCommGrpCat)` sur les SES
d'étages des crans `n` et `n + 1`, connecteur `S.δ` tué par
`cancel_epi` le long de `im d^{n-1}`, puis `L₃_exact` referme la SES des
conoyaux et le rang 0 l'itère en SES des étages `n + 1` — la flèche
d'étage `godementCanonicalMap (n + 2)` étant `godementMapHom (cokernel.map …)`
par `godementDChainMap_succ_right` (un `rfl`). **La Partie 108 a depuis livré la
cible par une autre route** : chasse générique sur les conoyaux **en tige**, où
l'exactitude de la résolution du terme droit est inconditionnelle, puis transport
par `C⁰` d'une suite courte exacte tigue — l'hypothèse `hres` de cette maquette
n'entre donc pas dans l'énoncé final. La **cible easy** de cette
maquette — `godementCanonicalMap_comp_zero`, le champ `zero` des SES
d'étages — est **prouvée à tout degré, sans aucune hypothèse** : cran `0` par
`godementMapHom_comp`, maillon générique `P (n+1) → Q n → P (n+2)` par
`cancel_epi` sur `cokernel.π` (`godementCokernelMap_comp`), et rang `1`
(forme `μ`) par la même mécanique sur les flèches de conoyaux des unités
(`godementCokernelMap_comp_rank_one`), **sans passer par le serpent** — le
serpent reste l'organe de la seule cible **hard**, dont l'énoncé est retiré
du code compilé (arbitrage ai-01 du 2026-11-19, #25661 : l'acceptance des
mères #25599/#25605 exige 0 → 0) et reste documenté en commentaire pour
ressuscitation verbatim ; le module est à `sorry` nul et la
`sorry-baseline` du lake reste 0.
-/

/-- **Le degré 0 de la nullité des flèches d'étages** (Partie 100, cran
d'amorçage, PROUVÉ) : `C⁰` d'un composé nul est nul — la fonctorialité de
`godementMapHom` (P96) transporte le champ `zero` du short complexe `S` au
degré `0`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex`. La nullité des flèches d'étages en
degré 0, dans la construction par pas canoniques : l'image `C⁰` d'un
complexe court est un complexe court -/
theorem godementCanonicalMap_comp_zero_zero {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} :
    godementCanonicalMap S.X₁ S.X₂ S.f 0 ≫ godementCanonicalMap S.X₂ S.X₃ S.g 0 = 0 := by
  rw [godementCanonicalMap_zero, godementCanonicalMap_zero]
  -- Le `show` ré-élabore le but avec les types canoniques propres
  -- (`godementPresheaf ⟶ godementPresheaf`) : le `rw` ci-dessus transporte le
  -- terme mais laisse au `CategoryStruct.comp` ses arguments implicites
  -- `godementCanonicalObj · 0`, et le `← godementMapHom_comp` ne peut pas
  -- unifier ses metavariables sur un composant mal typé syntaxiquement.
  show godementMapHom S.f ≫ godementMapHom S.g = 0
  rw [← godementMapHom_comp, S.zero, godementMapHom_zero]

/-- La verticale gauche du morphisme de flèches de degré `n + 1` est la
verticale droite du degré `n`.

**Renvoi Stacks** — *absent* : aucun pendant — lecture de la définition
récursive. La verticale gauche de l'action au degré `n + 1`, lue sur la
définition -/
theorem godementDChainMap_succ_left (F G : X.Presheaf AddCommGrpCat.{u}) (η : F ⟶ G)
    (n : ℕ) :
    (godementDChainMap F G η (n + 1)).left = (godementDChainMap F G η n).right :=
  rfl

/-- **Le maillon générique de transport de la nullité** (Partie 100) : si les
flèches d'étages composées sont nulles au degré `n + 1`, le composé des
flèches de conoyaux de degré `n` est nul. Le `cancel_epi` porte sur la
projection canonique du conoyau — épi par construction, donc **sans aucune
hypothèse** — et le calcul du milieu est la propriété de factorisation de
`cokernel.map` (`π ≫ map = verticale droite ≫ π`), la verticale droite du
carré de degré `n` étant la flèche d'étage de degré `n + 1`. Combiné à
`godementCanonicalMap_succ_two` et `godementMapHom_zero`, c'est le cran
inductif de la nullité des flèches d'étages : `P (n+1) → Q n → P (n+2)`,
pour tout `n ≥ 0` — donc tous les crans `≥ 2` une fois `P 1` acquis. Le
cran `1` (forme `μ`) n'est PAS une instance de ce maillon (son analogue
`Q_μ` se réduit circulairement à `P 1`) : il est fermé à part, **sans
hypothèse**, par `godementCokernelMap_comp_rank_one` — le serpent de rang
`0` reste réservé à la cible hard (`hsep` sur le connecteur `δ`).

**Renvoi Stacks** — *absent* : aucun pendant — brique de la route par
conoyaux. La nullité des flèches induites sur les conoyaux, sous l'hypothèse
de nullité au degré suivant — le chaînon de la récurrence dans la route par
pas canoniques -/
theorem godementCokernelMap_comp {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (n : ℕ)
    (h : godementCanonicalMap S.X₁ S.X₂ S.f (n + 1) ≫
      godementCanonicalMap S.X₂ S.X₃ S.g (n + 1) = 0) :
    godementCokernelMap S.X₁ S.X₂ S.f n ≫ godementCokernelMap S.X₂ S.X₃ S.g n = 0 := by
  refine (cancel_epi (cokernel.π (godementCanonicalD S.X₁ n))).mp ?_
  rw [comp_zero, ← Category.assoc]
  have e₁ : cokernel.π (godementCanonicalD S.X₁ n) ≫
      godementCokernelMap S.X₁ S.X₂ S.f n =
      godementCanonicalMap S.X₁ S.X₂ S.f (n + 1) ≫
      cokernel.π (godementCanonicalD S.X₂ n) := by
    simp only [godementCokernelMap, godementCanonicalMap, godementDChainMap_succ_left,
      cokernel.π_desc]
  have e₂ : cokernel.π (godementCanonicalD S.X₂ n) ≫
      godementCokernelMap S.X₂ S.X₃ S.g n =
      godementCanonicalMap S.X₂ S.X₃ S.g (n + 1) ≫
      cokernel.π (godementCanonicalD S.X₃ n) := by
    simp only [godementCokernelMap, godementCanonicalMap, godementDChainMap_succ_left,
      cokernel.π_desc]
  rw [e₁, Category.assoc, e₂, ← Category.assoc, h, zero_comp]

/-- **Le maillon de base du rang 1** (Partie 100) : le composé des deux
flèches de conoyaux des **unités** est nul, **sans aucune hypothèse** — ni
lemme du serpent, ni séparabilité. La preuve est calculatoire : la projection
canonique du conoyau de l'unité transporte chaque flèche de conoyaux en la
verticale droite du carré d'unité (`cokernel.π_desc`), d'où
`π₁ ≫ c₁μ ≫ c₂μ = C⁰(S.f) ≫ C⁰(S.g) ≫ π₃ = C⁰(S.f ≫ S.g) ≫ π₃ = C⁰ 0 ≫ π₃ = 0`
par `godementMapHom_comp`, `S.zero` et `godementMapHom_zero` ; la projection
étant un épi, `cancel_epi` conclut. C'est la pièce qui manquait au plancher de
l'induction `P (n+1) → Q n → P (n+2)` : le cran `1` ne relève donc **pas** du
connecteur du serpent de rang 0 — celui-ci reste l'organe de la cible hard
(mono/épi des étages et annihilation du connecteur par `hsep`/`hres`).

**Renvoi Stacks** — *absent* : aucun pendant — brique de la route par
conoyaux. Le cas de rang 1 de la même nullité, écrit sur `cokernel.map` -/
theorem godementCokernelMap_comp_rank_one
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} :
    cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
        (toGodement_naturality S.f) ≫
      cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g) = 0 := by
  refine (cancel_epi (cokernel.π (toGodement S.X₁))).mp ?_
  rw [comp_zero, ← Category.assoc]
  have e₁ : cokernel.π (toGodement S.X₁) ≫
      cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
        (toGodement_naturality S.f) =
      godementMapHom S.f ≫ cokernel.π (toGodement S.X₂) := by
    simp only [cokernel.map, cokernel.π_desc]
  have e₂ : cokernel.π (toGodement S.X₂) ≫
      cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g) =
      godementMapHom S.g ≫ cokernel.π (toGodement S.X₃) := by
    simp only [cokernel.map, cokernel.π_desc]
  rw [e₁, Category.assoc, e₂, ← Category.assoc, ← godementMapHom_comp, S.zero,
    godementMapHom_zero, zero_comp]

/-- **Le rang 1 de la cible facile** : le composé des flèches d'étages au
degré `1`. Par `godementCanonicalMap_one` aux deux facteurs il ne dépend que
des deux flèches de conoyaux des unités, et `← godementMapHom_comp` le ramène
au maillon de base `godementCokernelMap_comp_rank_one`, dont la nullité donne
`C⁰ 0 = 0`. Aucune hypothèse n'entre ici : le rang `1` est fermé.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex`. La nullité des flèches d'étages en
degré 1 -/
theorem godementCanonicalMap_comp_zero_one
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} :
    godementCanonicalMap S.X₁ S.X₂ S.f 1 ≫ godementCanonicalMap S.X₂ S.X₃ S.g 1 = 0 := by
  rw [godementCanonicalMap_one, godementCanonicalMap_one]
  show godementMapHom (cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f
        (godementMapHom S.f) (toGodement_naturality S.f)) ≫
      godementMapHom (cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g
        (godementMapHom S.g) (toGodement_naturality S.g)) = 0
  rw [← godementMapHom_comp, godementCokernelMap_comp_rank_one, godementMapHom_zero]

/-- **Cible prover : easy — le composé des flèches d'étages d'une SES est
nul** : pour un short complexe `S` de préfaisceaux, les flèches d'étages
composées `godementCanonicalMap S.f n ≫ godementCanonicalMap S.g n` sont
nulles à tout degré — le champ `zero` des SES d'étages de la Partie 100.
État de la récursion à deux temps : le cran `0` est prouvé
(`godementCanonicalMap_comp_zero_zero`) ; le maillon générique est prouvé
SANS hypothèse (`godementCokernelMap_comp`, par `cancel_epi` sur la
projection `cokernel.π` — épi par construction — et transport par
`cokernel.π_desc` le long des carrés `e₁`/`e₂`), de sorte que
`P (n+1) → Q n → P (n+2)` couvre tous les crans `≥ 2`. Le cran de base `1`
(forme `μ`) est fermé lui aussi, indépendamment : `P 1` se réduit, par
`godementCanonicalMap_one` et `← godementMapHom_comp`, à la nullité du
composé des flèches de conoyaux `c₁μ ≫ c₂μ` des verticales `μ = toGodement`,
laquelle est **calculatoire** (`godementCokernelMap_comp_rank_one`) — la
projection du conoyau de l'unité transporte les deux flèches en `C⁰(S.f)`,
`C⁰(S.g)`, et `godementMapHom_comp` / `S.zero` / `godementMapHom_zero`
annulent le composé. La conclusion `n = 0 | 1 | m + 2` ferme l'énoncé à tout
degré. Ce qui a été tenté puis écarté : (a) « `cokernel.map` d'un morphisme
nul est nul » (`cokernel.map_zero` lu à l'envers, verticale domaine vs
codomaine) — RÉSORBÉ, c'était la mauvaise route, pas une hypothèse
manquante ; (b) sortir le cran `1` par le **serpent de rang 0** (`L₃_exact`
de `SnakeInput`) — inutile : le serpent reste l'organe de la cible **hard**
(mono/épi des étages et annihilation du connecteur `δ` par `hsep`/`hres`),
pas celui de la nullité du composé.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`AlgebraicGeometry/Cohomology/GodementBoundedBelowResolution.lean:64`
`preservesZeroMorphisms_godementComplex`. La nullité des flèches d'étages à
tout degré `n` -/
theorem godementCanonicalMap_comp_zero {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (n : ℕ) :
    godementCanonicalMap S.X₁ S.X₂ S.f n ≫ godementCanonicalMap S.X₂ S.X₃ S.g n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact godementCanonicalMap_comp_zero_zero
    | 1 => exact godementCanonicalMap_comp_zero_one
    | m + 2 =>
      rw [godementCanonicalMap_succ_two, godementCanonicalMap_succ_two]
      show godementMapHom (godementCokernelMap S.X₁ S.X₂ S.f m) ≫
          godementMapHom (godementCokernelMap S.X₂ S.X₃ S.g m) = 0
      rw [← godementMapHom_comp,
        godementCokernelMap_comp m (ih (m + 1) (Nat.lt_succ_self (m + 1))),
        godementMapHom_zero]

/-! ### Partie 101 - SES des images `C⁰` au niveau préfaisceau, degré zéro aux tiges

La Partie 98 établissait la SES des images `C⁰` ouvert par ouvert. Les
foncteurs d'évaluation des préfaisceaux préservent les limites et colimites
finies et reflètent conjointement les isomorphismes :
`JointlyReflectIsomorphisms.shortExact_iff` transporte donc l'énoncé évalué
en énoncé catégorique dans la catégorie des préfaisceaux. Le foncteur tige,
exact, en donne la version tigée, et la rangée de degré zéro des complexes
canoniques s'identifie à la rangée des images `C⁰`
(`godementCanonicalMap_zero` est `rfl`) : c'est la base `n = 0` de la SES
degreewise. Les degrés `n + 1` (lemme du serpent aux tiges, annulation du
morphisme connectant via `isZero_stalk_homology_godementCanonicalComplex`)
et l'assemblage `shortExact_iff_degreewise_shortExact` vers la SES des
complexes canoniques restent la frontière nommée (les Parties 99-100 voisines ont livré la SES des étages pointwise). -/

/-- **Les évaluations des préfaisceaux reflètent conjointement les
isomorphismes** : un morphisme de préfaisceaux dont chaque composante est un
isomorphisme est un isomorphisme. Ce pont transporte les énoncés « ouvert par
ouvert » de la Partie 98 dans la catégorie des préfaisceaux. -/
private lemma jointlyReflectIsomorphisms_evaluationPresheaf (X : TopCat.{u}) :
    JointlyReflectIsomorphisms
      (fun U : (Opens X)ᵒᵖ =>
        (evaluation ((Opens X)ᵒᵖ) AddCommGrpCat.{u}).obj U) where
  isIso f hf := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun U => hf U

/-- **La suite exacte courte des images `C⁰`, au niveau préfaisceau** : si
`S` est courte exacte, la suite des images `C⁰` l'est aussi dans la catégorie
des préfaisceaux. La Partie 98 l'avait établi ouvert par ouvert ; les
foncteurs d'évaluation — qui préservent limites et colimites finies et
reflètent conjointement les isomorphismes — transportent l'énoncé évalué en
énoncé catégorique. Forme catégorique de la tranche 1 de la brique 3 de la
Partie 95.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche,
autre contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (0FKS clause (3)). La suite courte exacte
des images `C⁰`, au niveau préfaisceau, sans hypothèse de faisceau -/
theorem shortExact_godementMapHom {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) :
    (ShortComplex.mk (godementMapHom S.f) (godementMapHom S.g)
      (by rw [← godementMapHom_comp, S.zero, godementMapHom_zero])).ShortExact :=
  ((jointlyReflectIsomorphisms_evaluationPresheaf X).shortExact_iff _).mpr
    fun U => shortExact_app_godementMapHom hS U.unop

/-- **La SES des images `C⁰` en chaque tige** : le foncteur tige est exact
(`stalkFunctor_preservesHomology`), il transporte la SES catégorique
précédente en une SES de groupes abéliens en chaque point. C'est la rangée
de base, « degré zéro », de la SES degreewise des complexes canoniques.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche,
autre contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (0FKS clause (3)) ; le transport de
l'exactitude en tige est `Modules/Exactness.lean:77`
`exact_iff_stalkShortComplex_exact` et `Sheaf/Abelian.lean:75`
`shortExact_of_stalk`. La suite courte exacte des images `C⁰`, **lue en
tige** -/
theorem shortExact_stalk_godementMapHom {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (x₀ : X) :
    ((ShortComplex.mk (godementMapHom S.f) (godementMapHom S.g)
      (by rw [← godementMapHom_comp, S.zero, godementMapHom_zero])).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).ShortExact := by
  have h := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).exact_tfae.out 2 0
  exact h.mp inferInstance _ (shortExact_godementMapHom hS)

/-- **Le degré zéro de la SES degreewise, en chaque tige** : la rangée de
degré `0` des complexes canoniques, lue en chaque tige, est courte exacte.
C'est le cas de base `n = 0` de la SES degreewise nommée par la Partie 98 ;
les degrés suivants exigent le lemme du serpent aux tiges (tranche
suivante).

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche,
autre contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (0FKS clause (3)) ; le calcul
`Cohomology/GodementResolution/Stalk.lean:156` `singleConstantHomotopyEquiv`
porte sur le complexe de Moore d'un objet cosimplicial **constant**, ramené
au complexe concentré en degré `0` — non sur l'image `C⁰` d'une suite exacte
courte. La rangée de degré 0 des complexes canoniques, lue en tige — le même
énoncé que le précédent, dans les notations des complexes assemblés -/
theorem shortExact_stalk_godementCanonicalMap_zero
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} (hS : S.ShortExact) (x₀ : X) :
    (ShortComplex.mk
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
        (godementCanonicalMap S.X₁ S.X₂ S.f 0))
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
        (godementCanonicalMap S.X₂ S.X₃ S.g 0))
      (((ShortComplex.mk (godementMapHom S.f) (godementMapHom S.g)
        (by rw [← godementMapHom_comp, S.zero, godementMapHom_zero])).map
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).zero)).ShortExact :=
  shortExact_stalk_godementMapHom hS x₀
/-- **Partie 103 — la tranche degré 0 de la cible hard** : la SES des étages au
cran `0`, dans la forme exacte de l'énoncé retiré.

Au cran `0`, l'étage du complexe canonique est `C⁰` du terme
(`godementCanonicalObj_zero`) et la flèche d'étage est `C⁰` de la flèche du
short complexe (`godementCanonicalMap_zero`) : la SES des étages au cran `0`
est donc la SES `C⁰`-image de la SES `S` — c'est `shortExact_map_godementFunctor`
(Partie 99, rang 0), dont le champ `exact` est transporté jusqu'à la forme de
l'énoncé retiré. Le mono vient de la Partie 86 (`godementMapHom_mono`), l'épi
de la Partie 98 (`epi_godementMapHom_of_epi`).

**Depuis la Partie 108, les crans `n ≥ 1` sont livrés** : `shortExact_godementCanonicalObj`
est compilée à tout degré, sous `S.ShortExact` et `Mono (toGodement S.X₃)`, par la
route en tige (et non par le serpent esquissé ici). Ce que cette tranche laissait
ouvert à sa livraison — et c'était l'essentiel : les crans `n ≥ 1`. Là,
l'étage est `C⁰(coker dⁿ)` et la flèche d'étage est `C⁰` de la flèche de
conoyaux (`godementCanonicalMap_succ_two`) : la SES des étages exige la SES
des conoyaux `0 → coker dⁿ_{X₁} → coker dⁿ_{X₂} → coker dⁿ_{X₃} → 0`, donc
(a) l'annulation du connecteur `δ` par le lemme du serpent (`SnakeInput`) —
`hsep` tuant `ker μ_{X₃}` au cran d'amorçage, `hres` tuant `ker dⁿ` aux crans
suivants —, et (b) la monicité des flèches de conoyaux, qui passe par
`mono_cokernel_map_of_isPullback` : le carré des unités doit être un pullback.
`hsep` ne porte que sur le terme **droit** ; la séparéité du terme gauche est
une hypothèse à établir (ou à ajouter à l'énoncé) avant même le cran `1`.
**Réfutée par la Partie 104 ci-dessous** : la séparéité du terme gauche n'est
pas requise.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que
`f_* f^*` préserve les suites exactes courtes ; le pendant le plus proche,
autre contenu : `Cohomology/GodementResolution/StalkHomotopy.lean:558`
`quasiIso_godementAugmentation` (0FKS clause (3)). La rangée de degré 0 des
complexes canoniques, au niveau des préfaisceaux -/
theorem shortExact_godementCanonicalObj_zero
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f 0)
      (godementCanonicalMap S.X₂ S.X₃ S.g 0)
      (godementCanonicalMap_comp_zero 0)).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  refine ShortComplex.ShortExact.mk' ?_ (godementMapHom_mono S.f)
    (epi_godementMapHom_of_epi S.g)
  exact (shortExact_map_godementFunctor hS).exact

/- **Cible prover : hard — la SES des étages à tout degré, par récursion**
(P99 rang `n + 1`). Pour une SES `S` de préfaisceaux dont le terme droit est
**séparé** (`hsep : Mono (toGodement S.X₃)` : tue le connecteur à
l'amorçage, `ker μ_{X₃} = 0` sur les verticales `μ = toGodement`), la suite des
étages `0 → Cⁿ(S.X₁) → Cⁿ(S.X₂) → Cⁿ(S.X₃) → 0` est courte exacte à tout degré
`n`. Le rang 0 est `shortExact_map_godementFunctor` ; le cran `n + 1` exige la
SES des conoyaux (serpent, `δ = 0`), que le rang 0 itère ensuite — c'est le
théorème d'exactitude degreewise du foncteur « complexe canonique de Godement »
[God58, Chap. II §4.1].

**Tranches livrées** : cran `n = 0` (Partie 103, `shortExact_godementCanonicalObj_zero`),
cran `n = 1` (Partie 107, `shortExact_godementCanonicalObj_one`, sans `hres`), et
**tous les crans (Partie 108)** : `shortExact_godementCanonicalObj` est désormais
compilée, sous les seules hypothèses `S.ShortExact` et `Mono (toGodement S.X₃)` —
l'hypothèse `hres` de l'énoncé initial est **superflue** et a été supprimée : les
exactitudes requises de la résolution du terme droit sont celles des **tiges**
(`stalk_exact_godementCanonicalD`, `stalk_exact_toGodement_godementCanonicalDZero`),
inconditionnelles, et c'est `C⁰` qui transporte la SES tigue en SES de préfaisceaux.
La preuve n'emprunte pas la route du serpent esquissée ci-dessus (instance
`SnakeInput` des SES d'étages) mais une chasse générique dans `AddCommGrpCat`
sur les données de conoyaux, avec relèvement des cocycles — voir Partie 108.

-/

/-!
### Partie 104 — le carré des unités est un pullback : la séparéité du terme
gauche n'est pas requise

La Partie 103 a livré le cran `n = 0` de `shortExact_godementCanonicalObj` et
a nommé la frontière du cran `1` : la séparéité du terme **gauche** (`X₁`)
y paraissait requise — le commentaire de la Partie 103 l'écrit : « `hsep` ne
porte que sur le terme **droit** ; la séparéité du terme gauche est une
hypothèse à établir (ou à ajouter à l'énoncé) avant même le cran `1` ».

**Elle ne l'est pas.** Le lemme ci-dessous montre que le carré des unités

    X₁ ──f──▶ X₂        C⁰X₁ ──C⁰f──▶ C⁰X₂
    │         │          │            │
   μ₁        μ₂         μ₁           μ₂

est un **pullback** dès que le terme **droit** est séparé (`Mono (toGodement
S.X₃)`) et que la suite `0 → X₁ → X₂ → X₃ → 0` est courte exacte : la fibre du
carré est **bijective** — existence par `godementUnits_pullback`, unicité par
`godementUnits_pullback_unique`. C'est la brique qui débloque le cran `1` : la
forme `IsPullback` du même carré, obtenue par `mono_cokernel_map_of_isPullback`,
donnera la monicité de la flèche de conoyaux `coker μ₁ → coker μ₂` **sans
aucune hypothèse sur `X₁`**.

L'argument est **local** et ne mobilise que des faits de tige :

1. `C⁰f(z) = μ₂(y)` donne composante par composante `fₓ(z x) = germ_x(y)` ;
2. en composant par `gₓ` et en utilisant `g ∘ f = 0`, les germes de `g(y)` sont
   nuls — donc `g(y) = 0`, par **injectivité de l'unité de `X₃`** (c'est la
   seule séparéité employée, et elle porte sur le terme droit) ;
3. l'exactitude `ker g = im f` donne alors `x₀ ∈ X₁(U)` avec `f(x₀) = y` ;
4. `fₓ` injectif (mono de `S.f` transporté à la tige par AB5) donne
   `germ_x(x₀) = z x` ;
5. l'**unicité** ne demande que la monicité de `f` : deux sections de `X₁` sur
   `U` dont l'image par `f` est la même sont égales.

Aucun passage par le lemme du serpent n'est requis à ce niveau : la rigidité
des produits de tiges (`C⁰F(U) = ∏_{x ∈ U} Fₓ`) suffit.
-/

/-- **Le carré des unités est un pullback** : si la suite `0 → X₁ → X₂ → X₃ → 0`
est courte exacte et si `X₃` est **séparé** (`Mono (toGodement S.X₃)`), alors
toute section de Godement `z` de `C⁰X₁` dont l'image par `C⁰f` est une unité
de `C⁰X₂` provient d'une section de `X₁`.

La séparéité du terme **gauche** n'est pas requise : c'est le contenu de la
Partie 104. L'**unicité** de la section est le lemme
`godementUnits_pullback_unique` : elle ne demande que la monicité de `f`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`,
l'unité de Godement. Le **carré des unités** est un carré cartésien, sur les
sections : sous `Mono (toGodement S.X₃)`, toute section de `S.X₂` dont
l'unité est l'image d'une section de Godement de `S.X₁` se relève -/
theorem godementUnits_pullback {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) (U : Opens X)
    (y : ↥(S.X₂.obj (op U))) (z : godementSection S.X₁ U)
    (h : godementHomApp S.f U z = (toGodement S.X₂).app (op U) y) :
    ∃ x : ↥(S.X₁.obj (op U)),
      S.f.app (op U) x = y ∧ (toGodement S.X₁).app (op U) x = z := by
  -- L'unité de `X₃` est injective sur l'ouvert `U` : c'est la séparéité du
  -- terme droit, et la seule séparéité employée.
  have hinj : Function.Injective ((toGodement S.X₃).app (op U)) :=
    (AddCommGrpCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp hsep (op U))
  -- Les germes de `g(y)` sont nuls, composante par composante.
  have hgerm : ∀ x : U, S.X₃.germ U (x : X) x.2 (S.g.app (op U) y) = 0 := by
    intro x
    have hx := congrFun h x
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f (z x)
      = S.X₂.germ U (x : X) x.2 y at hx
    have hmg : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
        (S.X₂.germ U (x : X) x.2 y)
        = S.X₃.germ U (x : X) x.2 (S.g.app (op U) y) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply U (x : X) x.2 S.g y
    have hzf : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f (z x)) = 0 := by
      have happ : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f
          ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g) (z x)
          = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f (z x)) :=
        CategoryTheory.comp_apply _ _ _
      rw [← happ]
      have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f
          ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
          = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map (S.f ≫ S.g) :=
        (CategoryTheory.Functor.map_comp _ _ _).symm
      rw [hcomp, S.zero, CategoryTheory.Functor.map_zero]
      rfl
    have hgm2 : S.X₃.germ U (x : X) x.2 (S.g.app (op U) y)
        = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.g
            (S.X₂.germ U (x : X) x.2 y) := hmg.symm
    rw [hgm2, ← hx]
    exact hzf
  -- L'unité de `X₃` étant injective, `g(y)` est nul.
  have hunit : (toGodement S.X₃).app (op U) (S.g.app (op U) y)
      = (toGodement S.X₃).app (op U) 0 := by
    funext x
    change S.X₃.germ U (x : X) x.2 (S.g.app (op U) y) = S.X₃.germ U (x : X) x.2 0
    rw [hgerm x]
    exact (map_zero (ConcreteCategory.hom (S.X₃.germ U (x : X) x.2))).symm
  have hgzero : S.g.app (op U) y = 0 := hinj hunit
  -- L'exactitude de la suite donne `x₀ ∈ X₁(U)` avec `f(x₀) = y`.
  have hx0 : ∃ x : ↥(S.X₁.obj (op U)), S.f.app (op U) x = y := by
    have hU : (ShortComplex.mk (S.f.app (op U)) (S.g.app (op U))
        (shortComplex_app_zero U)).Exact :=
      (shortComplex_exact_iff_app (S := S)).mp hS.exact U
    rw [ShortComplex.ab_exact_iff] at hU
    exact hU y hgzero
  obtain ⟨x₀, hfx₀⟩ := hx0
  refine ⟨x₀, hfx₀, ?_⟩
  funext x
  change S.X₁.germ U (x : X) x.2 x₀ = z x
  have hgm : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f
      (S.X₁.germ U (x : X) x.2 x₀)
      = S.X₂.germ U (x : X) x.2 (S.f.app (op U) x₀) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U (x : X) x.2 S.f x₀
  have hx := congrFun h x
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f (z x)
    = S.X₂.germ U (x : X) x.2 y at hx
  have hzf : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f (z x)
      = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f
          (S.X₁.germ U (x : X) x.2 x₀) := by
    rw [← hfx₀] at hx
    rw [← hgm] at hx
    exact hx
  have hinjst : Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (x : X)).map S.f) := by
    refine TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (fun U => ?_) (x : X)
    exact (AddCommGrpCat.mono_iff_injective (S.f.app (op U))).mp
      ((NatTrans.mono_iff_mono_app S.f).mp hS.mono_f (op U))
  exact hinjst hzf.symm

/-- **Unicité de la section du carré des unités** : deux sections de `X₁` sur
`U` dont l'image par `f` est la même sont égales. Seule la **monicité de
`f`** est employée — ni la séparéité de `X₁`, ni celle de `X₃`.

C'est le complément de `godementUnits_pullback` : la fibre du carré des unités
est donc **bijective**, ce qui donne le pullback annoncé au cran `1`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`,
l'unité de Godement. L'unicité du relèvement — l'injectivité de `S.f` **sur
les sections**, qui ne demande que la monicité de `f` -/
theorem godementUnits_pullback_unique {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : Opens X) (y : ↥(S.X₂.obj (op U)))
    (x x' : ↥(S.X₁.obj (op U))) (hx : S.f.app (op U) x = y) (hx' : S.f.app (op U) x' = y) :
    x = x' := by
  have hinjf : Function.Injective (S.f.app (op U)) :=
    (AddCommGrpCat.mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app _).mp hS.mono_f (op U))
  exact hinjf (hx.trans hx'.symm)

/-!
### Partie 105 — la fibre du carré des unités est compatible avec la restriction

La Partie 104 a établi que la fibre du carré des unités est **bijective** —
existence par `godementUnits_pullback`, unicité par
`godementUnits_pullback_unique`. Mais une bijection **point par point** n'est
pas encore une construction **globale** : pour poser la forme `IsPullback` du
carré des unités — et tirer de là la monicité de la flèche de conoyaux
`coker μ₁ → coker μ₂` par `mono_cokernel_map_of_isPullback` — il faut que les
fibres se **recollent** en un morphisme de préfaisceaux, c'est-à-dire que la
bijection de fibre **respecte les restrictions**.

C'est ce que prouve la Partie 105 :

1. **Préservation** (`godementUnits_pullback_res`) : si `x` est un élément de
   fibre au-dessus de `V` (c'est-à-dire `f(x) = y` et `unit(x) = z`), alors la
   restriction de `x` à `U ⊆ V` est encore un élément de fibre au-dessus de
   `U` : les **deux** équations de fibre y sont transportées. La première
   vient de la **naturalité** de `S.f` (le morphisme de préfaisceaux commute
   aux restrictions) ; la seconde du fait que **le germe commute à la
   restriction** (`TopCat.Presheaf.germ_res_apply`).
2. **Unicité restreinte** (`godementUnits_pullback_res_unique`) : l'élément de
   fibre au-dessus de `U` n'est pas *un* élément de fibre, c'est **le**
   restreint de celui au-dessus de `V` — l'unicité de la Partie 104 appliquée
   en `U` identifie toute section de `X₁` dont l'image par `f` vaut
   `S.X₂.map i.op y` à la restriction de `x`.

Le premier lemme n'emploie **aucune hypothèse de short-exactitude** : c'est un
fait de naturalité. Le second en employe une (l'unicité de la Partie 104 en
dépend), mais **aucune** sur `X₁` : la séparéité du terme gauche reste
inutilisée, comme en Partie 104.

Ce qui manque encore, et que la Partie 105 ne fait pas : la moitié **existence**
du recollement — garantir que la donnée restreinte `(y', z')` relève bien, au
niveau de `U`, de la forme que la Partie 104 consomme (une section de Godement
de `C⁰X₁(U)`), de sorte que l'unicité restreinte puisse s'appliquer à un
élément qui **existe**. La Partie 105 fournit la moitié **unicité** ; la
question laissée ouverte est une **descente sur les tiges**, non une
difficulté d'algèbre.
-/

/-- **La fibre du carré des unités se restreint** : les deux équations de la
fibre — `f(x) = y` et `unit(x) = z` — sont **préservées par la restriction** à
un sous-ouvert `U ⊆ V`, et l'élément de fibre restreint est exactement
l'élément de `X₁(U)` obtenu par restriction de `x`.

C'est la **compatibilité par restriction** de la bijection de fibre de la
Partie 104, et c'est l'une des deux briques qui manquent pour la
**globaliser** : sans elle, la construction du pullback global du carré des
unités ne peut pas passer du point (`godementUnits_pullback`) au global — les
fibres ne se recollent pas en morphisme de préfaisceaux. Avec elle, la
compatibilité des fibres est acquise ; il reste la moitié **existence** du
recollement (la Partie 105 le dit en clair), et la forme `IsPullback` du même
carré, puis la monicité de la flèche de conoyaux `coker μ₁ → coker μ₂` par
`mono_cokernel_map_of_isPullback`, **sans aucune hypothèse sur `X₁`**.

L'argument est **local** et n'emploie **aucune hypothèse de short-exactitude**
— c'est un fait de naturalité, pas d'algèbre :

1. la première équation vient de la **naturalité** de `S.f` : le morphisme de
   préfaisceaux commute aux restrictions, donc `f` transporte l'image par
   restriction de `V` à l'image par restriction de `U` ;
2. la seconde vient du fait que **le germe commute à la restriction**
   (`TopCat.Presheaf.germ_res_apply`) : le germe en `x` de la section
   restreinte est le germe en `x` de la section d'origine.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`,
l'unité de Godement. La compatibilité du carré des unités avec la
**restriction** à un ouvert plus petit : le couple (relèvement, unité) se
restreint au couple attendu -/
theorem godementUnits_pullback_res {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    {U V : Opens X} (i : U ⟶ V) (y : ↥(S.X₂.obj (op V))) (z : godementSection S.X₁ V)
    (x : ↥(S.X₁.obj (op V))) (hx1 : S.f.app (op V) x = y)
    (hx2 : (toGodement S.X₁).app (op V) x = z) :
    S.f.app (op U) (S.X₁.map i.op x) = S.X₂.map i.op y ∧
      (toGodement S.X₁).app (op U) (S.X₁.map i.op x) = (godementPresheaf S.X₁).map i.op z := by
  refine ⟨?_, ?_⟩
  · have hnat : S.X₁.map i.op ≫ S.f.app (op U) = S.f.app (op V) ≫ S.X₂.map i.op :=
      S.f.naturality i.op
    have happ := congrArg
      (fun m : S.X₁.obj (op V) ⟶ S.X₂.obj (op U) => m x) hnat
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at happ
    rw [hx1] at happ
    exact happ
  · funext xU
    change S.X₁.germ U (xU : X) xU.2 (S.X₁.map i.op x) = _
    rw [godementPresheaf_map_apply]
    rw [← hx2]
    rw [TopCat.Presheaf.germ_res_apply]
    rfl

/-- **L'élément de fibre sur `U` est la restriction de l'élément de fibre sur
`V`** : l'unicité de la Partie 104 (`godementUnits_pullback_unique`),
appliquée en `U`, identifie toute section de `X₁` dont l'image par `f` est
`S.X₂.map i.op y` à la restriction de `x`.

C'est la **compatibilité de la bijection de fibre avec la restriction** : la
bijection `fibre ↦ section` de la Partie 104 respecte les restrictions, et
c'est la condition pour que les fibres se recollent point par point en un
morphisme de préfheaux — le geste qui manque encore pour poser la forme
`IsPullback` du carré des unités, et par là la monicité de la flèche de
conoyaux au cran `1`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`,
l'unité de Godement. L'unicité du relèvement restreint, parmi les sections
qui vérifient la première équation -/
theorem godementUnits_pullback_res_unique {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) {U V : Opens X} (i : U ⟶ V)
    (y : ↥(S.X₂.obj (op V))) (z : godementSection S.X₁ V)
    (x : ↥(S.X₁.obj (op V))) (hx1 : S.f.app (op V) x = y)
    (hx2 : (toGodement S.X₁).app (op V) x = z)
    (x' : ↥(S.X₁.obj (op U)))
    (hx'1 : S.f.app (op U) x' = S.X₂.map i.op y)
    (_hx'2 : (toGodement S.X₁).app (op U) x' = (godementPresheaf S.X₁).map i.op z) :
    x' = S.X₁.map i.op x := by
  exact godementUnits_pullback_unique (S := S) hS U (S.X₂.map i.op y) x'
    (S.X₁.map i.op x) hx'1 (godementUnits_pullback_res (S := S) i y z x hx1 hx2).1

/-!
### Partie 106 — le carré des unités est cartésien : la flèche d'étage au
degré `1` est un monomorphisme

La Partie 104 a établi la **bijection de fibre** du carré des unités ouvert
par ouvert, et la Partie 105 sa compatibilité avec la restriction. Il manquait
le passage au **carré cartésien global** dans la catégorie des préfaisceaux.
La Partie 106 le fournit par la réflexion conjointe des limites par les
foncteurs d'évaluation (`evaluationJointlyReflectsLimits`) : un carré de
préfaisceaux est un pullback dès que chacune de ses composantes, ouvert par
ouvert, en est un. La composition des relèvements point par point en un
morphisme de préfaisceaux n'est donc pas à construire à la main — la
réflexion conjointe la produit, et la compatibilité à la restriction de la
Partie 105 n'est pas requise pour ce passage.

L'ingrédient point par point est la Partie 104, sans rien de plus : à `U`
fixé, toute section `z` de `C⁰X₁(U)` dont l'image par `C⁰f` est l'unité d'une
section `y` de `X₂(U)` se relève **uniquement** en une section `x` de
`X₁(U)`. L'additivité du relèvement — que la Partie 104 n'énonce pas — suit
de cette unicité : `x + x'` et le relèvement de `y + y'` ont la même image
par `f`, donc sont égaux.

Conséquence, et c'est le but de la tranche : la flèche d'étage au degré `1`,
`godementCanonicalMap S.X₁ S.X₂ S.f 1 = C⁰(coker μ₁ → coker μ₂)`, est un
monomorphisme (`mono_godementCanonicalMap_one`) — la moitié **mono** de la
SES des étages au cran `1`. Elle s'obtient par
`Abelian.mono_cokernel_map_of_isPullback` (`CategoryTheory/Abelian/CommSq.lean`)
appliqué au carré des unités, puis par préservation des monomorphismes par
`C⁰` (`godementMapHom_mono`). La moitié **épi** au même cran (`Epi` de la
flèche `C⁰(coker μ₂) → C⁰(coker μ₃)`) et l'exactité médiane du complexe des
étages restent la frontière nommée : toutes deux se lisent sur la suite à six
termes du lemme du serpent (`SnakeInput.snake_lemma` : `ker μ₁ → ker μ₂ →
ker μ₃ → coker μ₁ → coker μ₂ → coker μ₃`), dont l'instance sur le diagramme
des unités n'est pas construite ici. Sous `hsep`, `ker μ₃` est nul — le
connecteur s'annule, et l'injectivité de `coker μ₁ → coker μ₂` est acquise
ici par la voie du carré cartésien, sans serpent.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ne dit que le
carré des unités `f_* f^*` est cartésien ; le pendant le plus proche,
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`, est
l'unité de Godement, sans propriété de carré cartésien — et, côté
préfaisceaux de modules,
`Cohomology/CechDerivedEffaceability/GodementResolution.lean:204`
`mono_godUnit` dit seulement que l'unité est mono. Le carré des unités
est un pullback — ouvert par ouvert, puis globalement -/

/-- **Le carré des unités est un carré cartésien** : pour une suite courte
exacte `0 → X₁ → X₂ → X₃ → 0` dont le terme droit est séparé, le carré

    X₁ ──μ₁──▶ C⁰X₁
    │           │
    f          C⁰f
    ▼           ▼
    X₂ ──μ₂──▶ C⁰X₂

est un pullback dans la catégorie des préfaisceaux de groupes abéliens. C'est
la forme globale de la bijection de fibre de la Partie 104, obtenue par
réflexion conjointe des limites par les évaluations : les relèvements
point par point se composent en un morphisme de préfaisceaux sans qu'aucune
hypothèse ne porte sur `X₁`.

**Renvoi Stacks** — *absent* : le pendant le plus proche —
`Cohomology/GodementResolution/Basic.lean:475` `godementAugmentation`, et
côté préfaisceaux de modules
`Cohomology/CechDerivedEffaceability/GodementResolution.lean:204`
`mono_godUnit`, l'unité qui est mono. Le carré des unités, cartésien dans
les préfaisceaux de groupes abéliens -/
theorem isPullback_godementUnits {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) :
    IsPullback (toGodement S.X₁) S.f (godementMapHom S.f) (toGodement S.X₂) := by
  refine ⟨⟨toGodement_naturality S.f⟩, ⟨?_⟩⟩
  apply evaluationJointlyReflectsLimits
  intro U
  -- La commutation du carré, composante par composante.
  have wU : (toGodement S.X₁).app U ≫ (godementMapHom S.f).app U
      = S.f.app U ≫ (toGodement S.X₂).app U := by
    have h := NatTrans.congr_app (toGodement_naturality S.f) U
    simpa using h
  -- La bijection de fibre de la Partie 104, en chaque ouvert.
  have key : ∀ (s : PullbackCone ((godementMapHom S.f).app U) ((toGodement S.X₂).app U))
      (t : ↥s.pt), ∃ x : ↥(S.X₁.obj U),
        S.f.app U x = s.snd t ∧ (toGodement S.X₁).app U x = s.fst t := by
    intro s t
    refine godementUnits_pullback (S := S) hS hsep U.unop (s.snd t) (s.fst t) ?_
    have hw := congrArg
      (fun (m : s.pt ⟶ (godementPresheaf S.X₂).obj U) => (ConcreteCategory.hom m) t)
      (PullbackCone.condition s)
    exact hw
  -- Le relèvement d'un cône : le choix de la Partie 104, additif par unicité.
  have hpc : IsLimit (PullbackCone.mk ((toGodement S.X₁).app U) (S.f.app U) wU) := by
    let lift (s : PullbackCone ((godementMapHom S.f).app U) ((toGodement S.X₂).app U)) :
        s.pt ⟶ S.X₁.obj U :=
      AddCommGrpCat.ofHom
        { toFun := fun t => (key s t).choose
          map_zero' :=
            godementUnits_pullback_unique (S := S) hS U.unop (s.snd 0) (key s 0).choose 0
              (key s 0).choose_spec.1 (by
                rw [map_zero (ConcreteCategory.hom (S.f.app U)),
                  map_zero (ConcreteCategory.hom s.snd)])
          map_add' := by
            intro a b
            exact godementUnits_pullback_unique (S := S) hS U.unop (s.snd (a + b))
              (key s (a + b)).choose ((key s a).choose + (key s b).choose)
              (key s (a + b)).choose_spec.1 (by
                rw [map_add (ConcreteCategory.hom (S.f.app U)),
                  (key s a).choose_spec.1, (key s b).choose_spec.1,
                  map_add (ConcreteCategory.hom s.snd)]) }
    refine PullbackCone.IsLimit.mk wU lift ?_ ?_ ?_
    · intro s
      ext t
      exact (key s t).choose_spec.2
    · intro s
      ext t
      exact (key s t).choose_spec.1
    · intro s m hm₁ hm₂
      ext t
      refine godementUnits_pullback_unique (S := S) hS U.unop (s.snd t) (m t)
        ((key s t).choose) ?_ (key s t).choose_spec.1
      have h := congrArg (fun (k : s.pt ⟶ S.X₂.obj U) => k t) hm₂
      simpa using h
  -- Transport du cône point par point vers l'image, par l'évaluation en `U`,
  -- du cône global : `PullbackCone.isLimitMapConePullbackConeEquiv` commute
  -- `PullbackCone.mk` et `Functor.mapCone`.
  have hpc' : IsLimit
      (PullbackCone.mk (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).map (toGodement S.X₁))
        (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).map S.f)
        (by simp only [← Functor.map_comp, toGodement_naturality S.f]) :
        PullbackCone (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).map (godementMapHom S.f))
          (((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U).map (toGodement S.X₂))) := hpc
  exact (isLimitMapConePullbackConeEquiv _ _).symm hpc'

/-- **La flèche de conoyaux des unités est un monomorphisme** : la flèche
`coker μ₁ → coker μ₂` induite par le carré des unités est mono, conséquence
directe du fait que ce carré est cartésien. C'est la moitié **mono** de la
suite des conoyaux `0 → coker μ₁ → coker μ₂ → coker μ₃ → 0` — l'injectivité de
sa première flèche non nulle. La moitié **épi** et l'exactitude en `coker μ₂`
restent à établir.

**Renvoi Stacks** — *couvert* : `mono_cokernel_map_of_exact`
(`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:84`,
Tag 010H) énonce en toute catégorie abélienne : rangée haute exacte, `T.f` mono,
`γ` mono, alors `cokernel.map α β f T.f comm₁.symm` est mono. C'est notre
situation, avec `T = C⁰S` (`T.f = godementMapHom S.f` mono par
`godementMapHom_mono`) et `γ = toGodement S.X₃` mono par `hsep` ; le carré
cartésien ci-dessus est la route du lac, `Abelian.mono_cokernel_map_of_isPullback`
en donne la même monicité. Le conoyau de l'unité de `X₁` s'injecte dans celui de
l'unité de `X₂` -/
theorem mono_cokernelMap_godementUnits {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) :
    Mono (cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
      (toGodement_naturality S.f)) :=
  Abelian.mono_cokernel_map_of_isPullback (isPullback_godementUnits hS hsep)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **La flèche d'étage au degré `1` est un monomorphisme** : c'est la moitié
mono de la SES des étages au cran `1`, transportée par `C⁰`
(`godementMapHom_mono`) depuis le monomorphisme des conoyaux des unités. La
première flèche du complexe des étages au degré `1` est donc injective, sous
les seules hypothèses de la suite courte exacte et de la séparéité du terme
droit — et sans aucune hypothèse sur `X₁`.

**Renvoi Stacks** — *partiel* : la monicité de `coker μ₁ → coker μ₂` est
l'instance du Tag 010H (`CokernelOfMonoMorphism.lean:84` `mono_cokernel_map_of_exact`,
rang `mono_cokernelMap_godementUnits`), et son transport par `C⁰` est le fait
propre au lac que `C⁰` préserve les monomorphismes (`godementMapHom_mono`,
`GodementMono.lean:97`), que Stacks n'énonce pas ; `godementCanonicalMap_one` est
un `rfl`. La flèche d'étage `C⁰(coker μ₁) → C⁰(coker μ₂)` est injective -/
theorem mono_godementCanonicalMap_one {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) :
    Mono (godementCanonicalMap S.X₁ S.X₂ S.f 1) := by
  have : Mono (cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
      (toGodement_naturality S.f)) := mono_cokernelMap_godementUnits hS hsep
  rw [godementCanonicalMap_one]
  exact godementMapHom_mono _

/-!
### Partie 107 — la suite courte exacte des étages au cran `1`

La Partie 106 a livré la moitié **mono** de la suite des étages au cran `1` :
la flèche `C⁰(coker μ₁ → coker μ₂)` est un monomorphisme, par le carré
cartésien des unités. Il y manquait la moitié **épi** (`C⁰(coker μ₂ → coker
μ₃)`) et l'exactitude médiane. Cette partie les établit et referme le cran `1` :
la suite `0 → C¹X₁ → C¹X₂ → C¹X₃ → 0` est courte exacte.

**L'organe est le lemme du serpent de Mathlib** (`ShortComplex.SnakeInput`,
`Algebra/Homology/ShortComplex/SnakeLemma.lean:64`), sur le diagramme des
unités : la rangée `L₁` est la suite courte exacte `S`, la rangée `L₂` son
image par `C⁰`, et la flèche verticale `v₁₂` porte les trois unités `μ₁`, `μ₂`,
`μ₃`. La rangée des conoyaux `L₃` est `0 → coker μ₁ → coker μ₂ → coker μ₃ → 0`
— exactement les flèches de conoyaux de la Partie 106 — et le serpent la donne
**exacte** (`L₃_exact`, même fichier, ligne 222) avec dernière flèche **épi**
(`epi_L₃_g`, ligne 204). La monicité de la première flèche n'est pas demandée
au serpent : elle est celle de la Partie 106, obtenue par le carré cartésien,
sous la seule séparéité du terme droit.

L'instance suit celle de `snakeInput` dans
`CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean:144` : le noyau
et le conoyau d'un morphisme de complexes courts se lisent terme à terme
(`ShortComplex.isLimitOfIsLimitπ` et `isColimitOfIsColimitπ`,
`Algebra/Homology/ShortComplex/Limits.lean:36` et `:169`).

Le transport par `C⁰` est celui du rang `0` (`shortExact_map_godementFunctor`) :
exactitude composante par composante (`exact_app_godementMapHom`), mono par
`godementMapHom_mono`, épi par `epi_godementMapHom_of_epi`. La flèche d'étage au
cran `1` étant, par définition, `C⁰` de la flèche de conoyaux
(`godementCanonicalMap_one`), la suite des étages au cran `1` est l'image par
`C⁰` de la suite des conoyaux des unités
(`map_godementFunctor_cokernelMapUnits`), et le lemme (a) du rang `0` s'y
applique tel quel.

**Renvoi Stacks** — *partiel* : la suite des étages au cran `1` est le fait du lac
(l'image `C⁰` d'une suite courte exacte n'a pas d'énoncé nommé chez Stacks) ; sa
moitié « suite des conoyaux » est le Tag 010H, dont le code Lean de Stacks donne la
forme générique (`shortExact_cokernelShortComplex`, `AxiomMath/Stacks` commit
`0fda2261`) — l'organe du lac, le serpent de Mathlib, y est enregistré comme ce même
Tag 010H.

Il reste à nommer : les crans `n ≥ 2`, où le connecteur doit être tué par
l'exactitude de la résolution (`hres`), et l'assemblage en suite exacte longue.
-/

/-- **L'entrée du serpent sur le diagramme des unités** : les deux rangées
exactes `S` et `C⁰S` (`g` épi, `C⁰f` mono), la flèche verticale des trois
unités, et les rangées de noyaux et de conoyaux lues terme à terme. La rangée
des conoyaux est celle des flèches de conoyaux de la Partie 106 ; son champ
`zero` est `godementCokernelMap_comp_rank_one`.

**Renvoi Stacks** — *partiel* : Stacks nomme la construction générique de l'entrée
du serpent à partir de deux rangées exactes (`snakeInputOfExactRows`, Tag 010H,
`StacksFrontier/Algebra/Homology/ShortComplex/SnakeLemmaExactRows.lean:54`, lu dans
`AxiomMath/Stacks` au commit `0fda2261`) ; ici c'est l'instance concrète sur le
diagramme des unités, dont la forme suit `snakeInput`
(`CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean:144`). -/
noncomputable def godementUnitsSnakeInput {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) : ShortComplex.SnakeInput (X.Presheaf AddCommGrpCat.{u}) where
  L₀ :=
    { f := kernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
        (toGodement_naturality S.f)
      g := kernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g)
      zero := by
        refine (cancel_mono (kernel.ι (toGodement S.X₃))).mp ?_
        simp [S.zero] }
  L₁ := S
  L₂ := ShortComplex.mk (godementMapHom S.f) (godementMapHom S.g)
    (by rw [← godementMapHom_comp, S.zero, godementMapHom_zero])
  L₃ :=
    { f := cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f (godementMapHom S.f)
        (toGodement_naturality S.f)
      g := cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g)
      zero := godementCokernelMap_comp_rank_one }
  v₀₁ := { τ₁ := kernel.ι _, τ₂ := kernel.ι _, τ₃ := kernel.ι _ }
  v₁₂ :=
    { τ₁ := toGodement S.X₁
      τ₂ := toGodement S.X₂
      τ₃ := toGodement S.X₃
      comm₁₂ := toGodement_naturality S.f
      comm₂₃ := toGodement_naturality S.g }
  v₂₃ := { τ₁ := cokernel.π _, τ₂ := cokernel.π _, τ₃ := cokernel.π _ }
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ <;>
      apply (KernelFork.isLimitMapConeEquiv _ _).2
    · exact kernelIsKernel _
    · exact kernelIsKernel _
    · exact kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ <;>
      apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2
    · exact cokernelIsCokernel _
    · exact cokernelIsCokernel _
    · exact cokernelIsCokernel _
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := shortComplex_exact_iff_app.mpr fun U => exact_app_godementMapHom hS.exact U
  mono_L₂_f := by
    have : Mono S.f := hS.mono_f
    exact godementMapHom_mono S.f

/-- **La dernière flèche de la suite des conoyaux est un épimorphisme** :
`coker μ₂ → coker μ₃` est épi — la moitié **épi** de la suite des conoyaux
`0 → coker μ₁ → coker μ₂ → coker μ₃ → 0` des unités. C'est le champ
`epi_L₃_g` du serpent, nourri par l'épimorphisme `C⁰g` : la rangée du bas a sa
dernière flèche épi, donc celle des conoyaux aussi.

**Renvoi Stacks** — *couvert* : `epi_cokernel_map_of_epi`
(`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:113`,
Tag 010H, lu dans `AxiomMath/Stacks` au commit `0fda2261`) énonce la même flèche
épi en toute catégorie abélienne ; ici elle est instanciée sur le diagramme des
unités, où `Epi (C⁰g)` vient de la courte exactitude de l'image `C⁰S`. L'organe est
`ShortComplex.SnakeInput.epi_L₃_g`
(`Algebra/Homology/ShortComplex/SnakeLemma.lean:204`). -/
theorem epi_cokernelMap_godementUnits {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) :
    Epi (cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
      (toGodement_naturality S.g)) := by
  have : Epi S.g := hS.epi_g
  have : Epi (godementUnitsSnakeInput hS).L₂.g := epi_godementMapHom_of_epi S.g
  exact (godementUnitsSnakeInput hS).epi_L₃_g

/-- **La suite des conoyaux des unités est courte exacte** :
`0 → coker μ₁ → coker μ₂ → coker μ₃ → 0`. La monicité de la première flèche est
celle de la Partie 106 (`mono_cokernelMap_godementUnits`, par le carré
cartésien) ; l'épimorphisme de la dernière et l'exactité médiane viennent du
serpent (`godementUnitsSnakeInput`). C'est la SES des conoyaux que la Partie 100
nommait comme condition du cran `n + 1`, ici au cran des unités.

**Renvoi Stacks** — *couvert* : `shortExact_cokernelShortComplex`
(`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125`,
Tag 010H, la forme consommée par le Tag 08AG) énonce la suite courte exacte des
conoyaux d'une échelle de suites courtes exactes avec `γ` mono ; ici c'est
l'instance sur le diagramme des unités. L'exactitude médiane est
`ShortComplex.SnakeInput.L₃_exact`
(`Algebra/Homology/ShortComplex/SnakeLemma.lean:222`), la monicité venant du carré
cartésien (Partie 106). -/
theorem shortExact_cokernelMap_godementUnits {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) :
    (ShortComplex.mk (cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f
        (godementMapHom S.f) (toGodement_naturality S.f))
      (cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g))
      (godementCokernelMap_comp_rank_one)).ShortExact :=
  ShortComplex.ShortExact.mk' (godementUnitsSnakeInput hS).L₃_exact
    (mono_cokernelMap_godementUnits hS hsep) (epi_cokernelMap_godementUnits hS)

set_option maxHeartbeats 1000000 in
/-- **La suite des étages au cran `1` est l'image par `C⁰` de la suite des
conoyaux des unités** — lecture `rfl` : la flèche d'étage au cran `1` est `C⁰`
de la flèche de conoyaux (`godementCanonicalMap_one`) et l'étage `C¹X` est le
préfaisceau de Godement du conoyau de l'unité.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks ; recalage
définitionnel entre deux notations du lac. -/
theorem map_godementFunctor_cokernelMapUnits
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} :
    (ShortComplex.mk (cokernel.map (toGodement S.X₁) (toGodement S.X₂) S.f
        (godementMapHom S.f) (toGodement_naturality S.f))
      (cokernel.map (toGodement S.X₂) (toGodement S.X₃) S.g (godementMapHom S.g)
        (toGodement_naturality S.g))
      (godementCokernelMap_comp_rank_one)).map godementFunctor =
      ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f 1)
        (godementCanonicalMap S.X₂ S.X₃ S.g 1) (godementCanonicalMap_comp_zero 1) := rfl

/-- **La suite des étages au cran `1` est courte exacte** : pour une suite
courte exacte `0 → X₁ → X₂ → X₃ → 0` de préfaisceaux dont le terme droit est
séparé (`Mono (toGodement S.X₃)`), la suite `0 → C¹X₁ → C¹X₂ → C¹X₃ → 0` est
courte exacte — le cran `1` de `shortExact_godementCanonicalObj`, l'énoncé retiré
du code compilé en Partie 100, dans sa forme exacte et **sans** l'hypothèse
`hres`, qui n'entre pas à ce cran. La suite des étages est l'image par `C⁰`
de la suite des conoyaux des unités (`map_godementFunctor_cokernelMapUnits`),
courte exacte par le serpent et le carré cartésien
(`shortExact_cokernelMap_godementUnits`) ; la courte exactitude passe à l'image
par le lemme (a) au rang `0` (`shortExact_map_godementFunctor`). Aucune
hypothèse ne porte sur `X₁`.

**Renvoi Stacks** — *partiel* : l'exactitude degreewise du complexe canonique de
Godement [God58, Chap. II §4.1] n'a pas d'énoncé nommé chez Stacks ; la moitié
« suite des conoyaux » est le Tag 010H (`shortExact_cokernelShortComplex`), et
l'image `C⁰` d'une suite courte exacte n'y est pas nommée — sa préservation est
celle du lac. La suite des étages au degré `1` est transportée d'une suite courte
exacte de conoyaux par `C⁰` -/
theorem shortExact_godementCanonicalObj_one {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) :
    (ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f 1)
      (godementCanonicalMap S.X₂ S.X₃ S.g 1)
      (godementCanonicalMap_comp_zero 1)).ShortExact := by
  rw [← map_godementFunctor_cokernelMapUnits]
  exact shortExact_map_godementFunctor (shortExact_cokernelMap_godementUnits hS hsep)

/-!
### Partie 108 — la cible hard : la suite des étages est courte exacte à tout degré

Les Parties 103 et 107 ont livré les crans `n = 0` et `n = 1` de
`shortExact_godementCanonicalObj`. Cette partie livre **tous les crans**, et
lève au passage l'hypothèse `hres` de l'énoncé initial : l'exactitude de la
résolution canonique du terme droit n'est requise qu'**en tige**, où elle est
inconditionnelle (`stalk_exact_godementCanonicalD`,
`stalk_exact_toGodement_godementCanonicalDZero`). L'architecture n'est pas
celle esquissée en Partie 100 (instance `SnakeInput` sur les SES d'étages et
annulation du connecteur `δ` par `hres`) mais une route en tige :

1. une chasse générique dans `AddCommGrpCat` (`shortExact_of_cokernelData_of_lift`)
   donne la courte exactitude des conoyaux sous **relèvement des cocycles** ;
2. en tige, ce relèvement vient de l'exactitude de la résolution du terme droit
   et de l'épimorphisme de l'étage **précédent**
   (`shortExact_stalk_cokernelMap_godementCanonicalD`) ;
3. `C⁰` ne voit que les tiges : une suite courte exacte tigue devient une suite
   courte exacte de préfaisceaux (`shortExact_map_godementFunctor_of_stalk`) ;
4. la suite des étages au degré `n + 2` est l'image par `C⁰` de la suite des
   conoyaux des différentielles au degré `n` (`map_godementFunctor_cokernelMap`),
   et la récurrence forte fournit les trois étages requis.

-/
/-- **Chasse générique dans `AddCommGrpCat`** : si deux suites courtes exactes
`Sₐ`, `Sᵦ` sont reliées par des verticales `d₁, d₂, d₃` qui commutent aux
carrés, et que `q₁, q₂, q₃` sont des données de conoyau (`Epi qᵢ`, `dᵢ ≫ qᵢ = 0`,
`ker q₂ ⊆ im d₂`, `ker q₃ ⊆ im d₃`), alors les flèches induites
`c₁ : Q₁ → Q₂`, `c₂ : Q₂ → Q₃` forment une suite courte exacte dès que les
**cocycles se relèvent sur la rangée du haut** :
`∀ y : Sₐ.X₃, d₃ y = 0 → ∃ z₂ : Sₐ.X₂, d₂ z₂ = 0 ∧ Sₐ.g z₂ = y`.
Sans ce relèvement, « conoyau d'un morphisme de suites courtes exactes » n'est
pas courte exacte en général : la monicité de `c₁` l'exige.

**Renvoi Stacks** — *partiel* : la SES des conoyaux d'une échelle de SES avec
`γ` mono est `shortExact_cokernelShortComplex`
(`StacksFrontier/Algebra/Homology/ShortComplex/CokernelOfMonoMorphism.lean:125`,
Tag 010H) ; ici la monicité n'est pas une hypothèse mais une conclusion de la
chasse, sous le relèvement des cocycles — la forme élémentaire du Tag 010H,
énoncée pour les groupes abéliens. -/
theorem shortExact_of_cokernelData_of_lift
    {Sₐ Sᵦ : ShortComplex AddCommGrpCat.{u}} {Q₁ Q₂ Q₃ : AddCommGrpCat.{u}}
    (hₐ : Sₐ.ShortExact) (hᵦ : Sᵦ.ShortExact)
    (d₁ : Sₐ.X₁ ⟶ Sᵦ.X₁) (d₂ : Sₐ.X₂ ⟶ Sᵦ.X₂) (d₃ : Sₐ.X₃ ⟶ Sᵦ.X₃)
    (w₁ : d₁ ≫ Sᵦ.f = Sₐ.f ≫ d₂) (w₂ : d₂ ≫ Sᵦ.g = Sₐ.g ≫ d₃)
    (q₁ : Sᵦ.X₁ ⟶ Q₁) (q₂ : Sᵦ.X₂ ⟶ Q₂) (q₃ : Sᵦ.X₃ ⟶ Q₃)
    (he₁ : Epi q₁) (hq₁ : d₁ ≫ q₁ = 0)
    (he₂ : Epi q₂) (hq₂ : d₂ ≫ q₂ = 0)
    (hk₂ : ∀ b : Sᵦ.X₂, q₂ b = 0 → ∃ a, d₂ a = b)
    (he₃ : Epi q₃)
    (hk₃ : ∀ b : Sᵦ.X₃, q₃ b = 0 → ∃ a, d₃ a = b)
    (c₁ : Q₁ ⟶ Q₂) (c₂ : Q₂ ⟶ Q₃)
    (e₁ : q₁ ≫ c₁ = Sᵦ.f ≫ q₂) (e₂ : q₂ ≫ c₂ = Sᵦ.g ≫ q₃) (ez : c₁ ≫ c₂ = 0)
    (hlift : ∀ y : Sₐ.X₃, d₃ y = 0 → ∃ z₂ : Sₐ.X₂, d₂ z₂ = 0 ∧ Sₐ.g z₂ = y) :
    (ShortComplex.mk c₁ c₂ ez).ShortExact := by
  have hexS : ∀ (T : ShortComplex AddCommGrpCat.{u}), T.ShortExact →
      ∀ x₂ : T.X₂, T.g x₂ = 0 → ∃ x₁ : T.X₁, T.f x₁ = x₂ :=
    fun T hT _ hx₂ => AddMonoidHom.mem_range.1 ((ShortComplex.ab_exact_iff_ker_le_range.mp
      hT.exact) (AddMonoidHom.mem_ker.2 hx₂))
  have sqf (a : Sₐ.X₁) : d₂ (Sₐ.f a) = Sᵦ.f (d₁ a) := by
    have h : (d₁ ≫ Sᵦ.f) a = (Sₐ.f ≫ d₂) a :=
      congrArg (fun α : Sₐ.X₁ ⟶ Sᵦ.X₂ => α a) w₁
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
    exact h.symm
  have sqg (b : Sₐ.X₂) : d₃ (Sₐ.g b) = Sᵦ.g (d₂ b) := by
    have h : (d₂ ≫ Sᵦ.g) b = (Sₐ.g ≫ d₃) b :=
      congrArg (fun α : Sₐ.X₂ ⟶ Sᵦ.X₃ => α b) w₂
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
    exact h.symm
  have sqe₁ (b : Sᵦ.X₁) : c₁ (q₁ b) = q₂ (Sᵦ.f b) := by
    have h : (q₁ ≫ c₁) b = (Sᵦ.f ≫ q₂) b :=
      congrArg (fun α : Sᵦ.X₁ ⟶ Q₂ => α b) e₁
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
    exact h
  have sqe₂ (b : Sᵦ.X₂) : c₂ (q₂ b) = q₃ (Sᵦ.g b) := by
    have h : (q₂ ≫ c₂) b = (Sᵦ.g ≫ q₃) b :=
      congrArg (fun α : Sᵦ.X₂ ⟶ Q₃ => α b) e₂
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
    exact h
  have zeroSᵦ (b : Sᵦ.X₁) : Sᵦ.g (Sᵦ.f b) = 0 := by
    have h : (Sᵦ.f ≫ Sᵦ.g) b = 0 := by rw [Sᵦ.zero]; simp
    exact h
  have kerq₁ (b : Sₐ.X₁) : q₁ (d₁ b) = 0 := by
    have h : (d₁ ≫ q₁) b = 0 := by rw [hq₁]; simp
    exact h
  have kerq₂ (b : Sₐ.X₂) : q₂ (d₂ b) = 0 := by
    have h : (d₂ ≫ q₂) b = 0 := by rw [hq₂]; simp
    exact h
  -- (a) epimorphisme
  have hepi : Epi c₂ := by
    have h : Epi (Sᵦ.g ≫ q₃) := epi_comp' hᵦ.epi_g he₃
    exact epi_of_epi_fac e₂
  -- (b) monomorphisme
  have hmono : Mono c₁ := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro y z hy
    obtain ⟨b₁, rfl⟩ := (AddCommGrpCat.epi_iff_surjective q₁).mp he₁ y
    obtain ⟨b₂, rfl⟩ := (AddCommGrpCat.epi_iff_surjective q₁).mp he₁ z
    have hinj : Function.Injective Sᵦ.f := (AddCommGrpCat.mono_iff_injective _).mp hᵦ.mono_f
    have hinj₀ : ∀ b : Sᵦ.X₁, c₁ (q₁ b) = 0 → q₁ b = 0 := by
      intro b₁ hy'
      have hy₂ : q₂ (Sᵦ.f b₁) = 0 := by rw [← sqe₁ b₁]; exact hy'
      obtain ⟨b₂, hb₂⟩ := hk₂ _ hy₂
      have hz₃ : d₃ (Sₐ.g b₂) = 0 := by rw [sqg b₂, hb₂, zeroSᵦ b₁]
      obtain ⟨z₂, hz₂, hg₂⟩ := hlift _ hz₃
      have hker : Sₐ.g (b₂ - z₂) = 0 := by simp only [map_sub, hg₂, sub_self]
      obtain ⟨a₁, ha₁⟩ := hexS Sₐ hₐ _ hker
      have hEq : Sᵦ.f b₁ = Sᵦ.f (d₁ a₁) := by
        calc Sᵦ.f b₁ = d₂ b₂ := hb₂.symm
          _ = d₂ (z₂ + Sₐ.f a₁) := by rw [ha₁, add_sub_cancel]
          _ = d₂ z₂ + d₂ (Sₐ.f a₁) := by simp only [map_add]
          _ = Sᵦ.f (d₁ a₁) := by rw [hz₂, zero_add, sqf a₁]
      have hb₁ : b₁ = d₁ a₁ := hinj hEq
      rw [hb₁]
      exact kerq₁ a₁
    have hsub : c₁ (q₁ (b₁ - b₂)) = 0 := by simp only [map_sub, hy, sub_self]
    have hz := hinj₀ _ hsub
    have hdiff : q₁ b₁ - q₁ b₂ = 0 := by simp only [← map_sub, hz]
    exact sub_eq_zero.mp hdiff
  -- (c) exactite mediane
  have hex : ∀ y : Q₂, c₂ y = 0 → ∃ x : Q₁, c₁ x = y := by
    intro y hy
    obtain ⟨b₂, rfl⟩ := (AddCommGrpCat.epi_iff_surjective q₂).mp he₂ y
    have hy₃ : q₃ (Sᵦ.g b₂) = 0 := by rw [← sqe₂ b₂]; exact hy
    obtain ⟨b₃, hb₃⟩ := hk₃ _ hy₃
    obtain ⟨a₂, ha₂⟩ := (AddCommGrpCat.epi_iff_surjective Sₐ.g).mp hₐ.epi_g b₃
    have hker : Sᵦ.g (b₂ - d₂ a₂) = 0 := by simp only [map_sub, ← sqg a₂, ha₂, hb₃, sub_self]
    obtain ⟨b₁, hb₁⟩ := hexS Sᵦ hᵦ _ hker
    exact ⟨q₁ b₁, by simp only [sqe₁ b₁, hb₁, map_sub, kerq₂ a₂, sub_zero]⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.ab_exact_iff_ker_le_range.mpr
    (fun y hy => AddMonoidHom.mem_range.2 (hex y (AddMonoidHom.mem_ker.1 hy)))) hmono hepi

/-- **En tige, la suite des conoyaux des différentielles est courte exacte** :
à tout degré `n`, dès que les étages `E(m)` sont courts exacts pour `m ≤ n + 1`,
la suite `coker D₁ⁿ → coker D₂ⁿ → coker D₃ⁿ`, vue au foncteur tige en `x₀`, est
courte exacte. La chasse est celle du lemme précédent, appliquée aux rangées en
tige des étages `E(n)` et `E(n+1)` ; les données de conoyau viennent de
l'exactitude du foncteur tige (`preservesFiniteColimits_tfae` : les conoyaux sont
préservés), et le relèvement des cocycles de l'exactitude en tige de la résolution
du terme droit : en degré `0`, `stalk_exact_toGodement_godementCanonicalDZero` et
l'épimorphisme `S.g` ; en degré `m + 1`, `stalk_exact_godementCanonicalD S.X₃ x₀ m`
et l'épimorphisme de `E(m).g`. **L'étage `m` sert au relèvement du degré `m + 1`** :
c'est pourquoi la récurrence de la cible porte trois étages consécutifs.

**Renvoi Stacks** — *absent* : aucun énoncé nommé chez Stacks sur les conoyaux
des différentielles de la résolution canonique ; le pendant homotopique en tige
est `StalkHomotopy.lean:520/558`. -/
theorem shortExact_stalk_cokernelMap_godementCanonicalD
    {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})} {n : ℕ} (hS : S.ShortExact) (x₀ : X)
    (hE : ∀ m : ℕ, m ≤ n + 1 → (ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f m)
      (godementCanonicalMap S.X₂ S.X₃ S.g m)
      (godementCanonicalMap_comp_zero m)).ShortExact) :
    ((ShortComplex.mk (godementCokernelMap S.X₁ S.X₂ S.f n)
      (godementCokernelMap S.X₂ S.X₃ S.g n)
      (godementCokernelMap_comp n (godementCanonicalMap_comp_zero (n + 1)))).map
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).ShortExact := by
  set F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀ with hFdef
  -- l'exactitude du foncteur tige, et les rangees en tige
  have hexact := F.exact_tfae.out 2 0
  have hAn := hexact.mp inferInstance _ (hE n (by omega))
  have hAn1 := hexact.mp inferInstance _ (hE (n + 1) (by omega))
  have hSx := hexact.mp inferInstance _ hS
  -- donnees de conoyau en tige
  have hlim := F.exact_tfae.out 2 3
  have hcol : PreservesFiniteColimits F := (hlim.mp inferInstance).2
  have hlimc := F.preservesFiniteColimits_tfae
  have hlimc' := hlimc.out 3 1
  have hπ (A B : X.Presheaf AddCommGrpCat.{u}) (D : A ⟶ B) :
      (((ShortComplex.mk D (cokernel.π D) (cokernel.condition D)).map F).Exact ∧
        Epi (F.map (cokernel.π D))) :=
    hlimc'.mp hcol _ ⟨ShortComplex.exact_cokernel D, inferInstance⟩
  -- carres
  have hsquare₁ : cokernel.π (godementCanonicalD S.X₁ n) ≫ godementCokernelMap S.X₁ S.X₂ S.f n
      = godementCanonicalMap S.X₁ S.X₂ S.f (n + 1) ≫
        cokernel.π (godementCanonicalD S.X₂ n) := by
    simp only [godementCokernelMap, godementCanonicalMap, godementDChainMap_succ_left,
      cokernel.π_desc]
  have hsquare₂ : cokernel.π (godementCanonicalD S.X₂ n) ≫ godementCokernelMap S.X₂ S.X₃ S.g n
      = godementCanonicalMap S.X₂ S.X₃ S.g (n + 1) ≫
        cokernel.π (godementCanonicalD S.X₃ n) := by
    simp only [godementCokernelMap, godementCanonicalMap, godementDChainMap_succ_left,
      cokernel.π_desc]
  have he₁ : F.map (cokernel.π (godementCanonicalD S.X₁ n)) ≫
      F.map (godementCokernelMap S.X₁ S.X₂ S.f n)
      = F.map (godementCanonicalMap S.X₁ S.X₂ S.f (n + 1)) ≫
        F.map (cokernel.π (godementCanonicalD S.X₂ n)) := by
    rw [← F.map_comp, ← F.map_comp, hsquare₁]
  have he₂ : F.map (cokernel.π (godementCanonicalD S.X₂ n)) ≫
      F.map (godementCokernelMap S.X₂ S.X₃ S.g n)
      = F.map (godementCanonicalMap S.X₂ S.X₃ S.g (n + 1)) ≫
        F.map (cokernel.π (godementCanonicalD S.X₃ n)) := by
    rw [← F.map_comp, ← F.map_comp, hsquare₂]
  have hez : F.map (godementCokernelMap S.X₁ S.X₂ S.f n) ≫
      F.map (godementCokernelMap S.X₂ S.X₃ S.g n) = 0 := by
    rw [← F.map_comp, godementCokernelMap_comp n (godementCanonicalMap_comp_zero (n + 1)),
      F.map_zero]
  have hw₁ : F.map (godementCanonicalD S.X₁ n) ≫
      F.map (godementCanonicalMap S.X₁ S.X₂ S.f (n + 1))
      = F.map (godementCanonicalMap S.X₁ S.X₂ S.f n) ≫ F.map (godementCanonicalD S.X₂ n) := by
    rw [← F.map_comp, ← F.map_comp, godementCanonicalD_map]
  have hw₂ : F.map (godementCanonicalD S.X₂ n) ≫
      F.map (godementCanonicalMap S.X₂ S.X₃ S.g (n + 1))
      = F.map (godementCanonicalMap S.X₂ S.X₃ S.g n) ≫ F.map (godementCanonicalD S.X₃ n) := by
    rw [← F.map_comp, ← F.map_comp, godementCanonicalD_map]
  -- relevement des cocycles en tige : le cas 0
  have hlift0 : ∀ z₃ : F.obj (godementCanonicalObj S.X₃ 0),
      F.map (godementCanonicalD S.X₃ 0) z₃ = 0 →
      ∃ z₂ : F.obj (godementCanonicalObj S.X₂ 0),
        F.map (godementCanonicalD S.X₂ 0) z₂ = 0 ∧
        F.map (godementCanonicalMap S.X₂ S.X₃ S.g 0) z₂ = z₃ := by
    intro z₃ hz₃
    have hz₃' : F.map (godementCanonicalDZero S.X₃) z₃ = 0 := hz₃
    obtain ⟨x₃, hx₃₀⟩ := AddMonoidHom.mem_range.1 ((ShortComplex.ab_exact_iff_ker_le_range.mp
      (stalk_exact_toGodement_godementCanonicalDZero S.X₃ x₀)) (AddMonoidHom.mem_ker.2 hz₃'))
    have hx₃ : F.map (toGodement S.X₃) x₃ = z₃ := hx₃₀
    obtain ⟨a₂, ha₂⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hSx.epi_g x₃
    refine ⟨F.map (toGodement S.X₂) a₂, ?_, ?_⟩
    · have h1 : F.map (toGodement S.X₂) ≫ F.map (godementCanonicalDZero S.X₂) = 0 := by
        rw [← F.map_comp, toGodement_comp_godementCanonicalDZero, F.map_zero]
      have h2 : (F.map (toGodement S.X₂) ≫ F.map (godementCanonicalDZero S.X₂)) a₂ = 0 := by
        have hz := congrArg
          (fun α : F.obj S.X₂ ⟶ F.obj (godementPresheaf (cokernel (toGodement S.X₂))) => α a₂) h1
        have hz' : (F.map (toGodement S.X₂) ≫ F.map (godementCanonicalDZero S.X₂)) a₂ = (0 : F.obj S.X₂ ⟶ F.obj (godementPresheaf (cokernel (toGodement S.X₂)))) a₂ := hz
        have hzero : (0 : F.obj S.X₂ ⟶ F.obj (godementPresheaf (cokernel (toGodement S.X₂)))) a₂ = 0 := rfl
        exact hz'.trans hzero
      exact h2
    · have hnat : F.map (toGodement S.X₂) ≫ F.map (godementMapHom S.g)
          = F.map S.g ≫ F.map (toGodement S.X₃) := by
        rw [← F.map_comp, ← F.map_comp, toGodement_naturality]
      have hstep := congrArg
        (fun α : F.obj S.X₂ ⟶ F.obj (godementFunctor.obj S.X₃) => α a₂) hnat
      have h2 : (F.map S.g ≫ F.map (toGodement S.X₃)) a₂ = z₃ := by
        show F.map (toGodement S.X₃) (F.map S.g a₂) = z₃
        have ha₂' : F.map S.g a₂ = x₃ := ha₂
        rw [ha₂']
        exact hx₃
      show (F.map (toGodement S.X₂) ≫ F.map (godementMapHom S.g)) a₂ = z₃
      exact hstep.trans h2
  -- relevement en degre m+1 : il faut la SES de l'etage m
  have hliftS (m : ℕ)
      (hEm : ((ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f m)
        (godementCanonicalMap S.X₂ S.X₃ S.g m) (godementCanonicalMap_comp_zero m)).map
        F).ShortExact) : ∀ z₃ : F.obj (godementCanonicalObj S.X₃ (m + 1)),
      F.map (godementCanonicalD S.X₃ (m + 1)) z₃ = 0 →
      ∃ z₂ : F.obj (godementCanonicalObj S.X₂ (m + 1)),
        F.map (godementCanonicalD S.X₂ (m + 1)) z₂ = 0 ∧
        F.map (godementCanonicalMap S.X₂ S.X₃ S.g (m + 1)) z₂ = z₃ := by
    intro z₃ hz₃
    obtain ⟨y₃, hy₃₀⟩ := AddMonoidHom.mem_range.1 ((ShortComplex.ab_exact_iff_ker_le_range.mp
      (stalk_exact_godementCanonicalD S.X₃ x₀ m)) (AddMonoidHom.mem_ker.2 hz₃))
    have hy₃ : F.map (godementCanonicalD S.X₃ m) y₃ = z₃ := hy₃₀
    obtain ⟨a₂, ha₂⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hEm.epi_g y₃
    have ha₂' : F.map (godementCanonicalMap S.X₂ S.X₃ S.g m) a₂ = y₃ := ha₂
    refine ⟨F.map (godementCanonicalD S.X₂ m) a₂, ?_, ?_⟩
    · have hmap : F.map (godementCanonicalD S.X₂ m) ≫ F.map (godementCanonicalD S.X₂ (m + 1)) = 0 := by
        rw [← F.map_comp, godementCanonicalD_comp_zero, F.map_zero]
      have hz := congrArg
        (fun α : F.obj (godementCanonicalObj S.X₂ m) ⟶ F.obj (godementCanonicalObj S.X₂ (m + 2)) => α a₂) hmap
      have hz' : (F.map (godementCanonicalD S.X₂ m) ≫ F.map (godementCanonicalD S.X₂ (m + 1))) a₂ = (0 : F.obj (godementCanonicalObj S.X₂ m) ⟶ F.obj (godementCanonicalObj S.X₂ (m + 2))) a₂ := hz
      have hzero : (0 : F.obj (godementCanonicalObj S.X₂ m) ⟶ F.obj (godementCanonicalObj S.X₂ (m + 2))) a₂ = 0 := rfl
      exact hz'.trans hzero
    · calc F.map (godementCanonicalMap S.X₂ S.X₃ S.g (m + 1))
            (F.map (godementCanonicalD S.X₂ m) a₂)
          = (F.map (godementCanonicalD S.X₂ m) ≫
              F.map (godementCanonicalMap S.X₂ S.X₃ S.g (m + 1))) a₂ := rfl
        _ = (F.map (godementCanonicalMap S.X₂ S.X₃ S.g m) ≫
              F.map (godementCanonicalD S.X₃ m)) a₂ := by
            rw [← F.map_comp, ← F.map_comp, godementCanonicalD_map]
        _ = F.map (godementCanonicalD S.X₃ m)
              (F.map (godementCanonicalMap S.X₂ S.X₃ S.g m) a₂) := rfl
        _ = F.map (godementCanonicalD S.X₃ m) y₃ := by rw [ha₂']
        _ = z₃ := hy₃
  have hlift : ∀ z₃ : F.obj (godementCanonicalObj S.X₃ n),
      F.map (godementCanonicalD S.X₃ n) z₃ = 0 →
      ∃ z₂ : F.obj (godementCanonicalObj S.X₂ n),
        F.map (godementCanonicalD S.X₂ n) z₂ = 0 ∧
        F.map (godementCanonicalMap S.X₂ S.X₃ S.g n) z₂ = z₃ := by
    cases n with
    | zero => exact hlift0
    | succ m => exact hliftS m (hexact.mp inferInstance _ (hE m (by omega)))
  have hk (A B : X.Presheaf AddCommGrpCat.{u}) (D : A ⟶ B) :
      ∀ b : F.obj B, F.map (cokernel.π D) b = 0 → ∃ a, F.map D a = b :=
    fun _ hb => AddMonoidHom.mem_range.1 ((ShortComplex.ab_exact_iff_ker_le_range.mp
      (hπ A B D).1) (AddMonoidHom.mem_ker.2 hb))
  have hq₁ : F.map (godementCanonicalD S.X₁ n) ≫ F.map (cokernel.π (godementCanonicalD S.X₁ n)) = 0 := by
    have h := congrArg (fun α => F.map α) (cokernel.condition (godementCanonicalD S.X₁ n))
    rw [F.map_comp, F.map_zero] at h
    exact h
  have hq₂ : F.map (godementCanonicalD S.X₂ n) ≫ F.map (cokernel.π (godementCanonicalD S.X₂ n)) = 0 := by
    have h := congrArg (fun α => F.map α) (cokernel.condition (godementCanonicalD S.X₂ n))
    rw [F.map_comp, F.map_zero] at h
    exact h
  exact shortExact_of_cokernelData_of_lift hAn hAn1
    (F.map (godementCanonicalD S.X₁ n)) (F.map (godementCanonicalD S.X₂ n))
    (F.map (godementCanonicalD S.X₃ n)) hw₁ hw₂
    (F.map (cokernel.π (godementCanonicalD S.X₁ n)))
    (F.map (cokernel.π (godementCanonicalD S.X₂ n)))
    (F.map (cokernel.π (godementCanonicalD S.X₃ n)))
    (hπ _ _ _).2 hq₁
    (hπ _ _ _).2 hq₂
    (hk _ _ _)
    (hπ _ _ _).2 (hk _ _ _)
    (F.map (godementCokernelMap S.X₁ S.X₂ S.f n))
    (F.map (godementCokernelMap S.X₂ S.X₃ S.g n))
    he₁ he₂ hez hlift

set_option maxHeartbeats 2000000 in
/-- **Recalage définitionnel** : l'image par `C⁰` de la suite des conoyaux des
différentielles au degré `n` est la suite des étages au degré `n + 2` — lecture
`rfl`, comme `map_godementFunctor_cokernelMapUnits` au cran `1`.

**Renvoi Stacks** — *absent* : recalage définitionnel entre deux notations du lac. -/
theorem map_godementFunctor_cokernelMap {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (n : ℕ) :
    (ShortComplex.mk (godementCokernelMap S.X₁ S.X₂ S.f n)
      (godementCokernelMap S.X₂ S.X₃ S.g n)
      (godementCokernelMap_comp n (godementCanonicalMap_comp_zero (n + 1)))).map godementFunctor =
      ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f (n + 2))
        (godementCanonicalMap S.X₂ S.X₃ S.g (n + 2))
        (godementCanonicalMap_comp_zero (n + 2)) := rfl

/-- **`C⁰` transporte une suite courte exacte tigue en suite courte exacte de
préfaisceaux** : si `T` est un complexe court de préfaisceaux de groupes abéliens
dont chaque tige est courte exacte, alors `T.map godementFunctor` est courte exacte.
La raison est que `G(F)(U) = ∏_{x ∈ U} F_x` **ne voit que les tiges** : monicité,
épimorphisme et exactitude médiane se vérifient composante par composante, et le
choix d'un antécédent par composante est un choix de fonctions (Classical.choice).

**Renvoi Stacks** — *absent* : la préservation des suites courtes exactes par `C⁰`
sous hypothèse tigue n'y est pas nommée ; c'est le pendant tigue du lemme (a) du lac. -/
theorem shortExact_map_godementFunctor_of_stalk
    {T : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hT : ∀ x₀ : X, (T.map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀)).ShortExact) :
    (T.map godementFunctor).ShortExact := by
  have hmono : Mono ((T.map godementFunctor).f) := by
    rw [NatTrans.mono_iff_mono_app]
    intro V
    rw [AddCommGrpCat.mono_iff_injective]
    obtain ⟨U⟩ := V
    intro s s' h
    funext x
    have hx : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((x : U) : X)).map T.f (s x)
        = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((x : U) : X)).map T.f (s' x) :=
      congrFun h x
    have hmonoX : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((x : U) : X)).map T.f) :=
      (hT ((x : U) : X)).mono_f
    exact (AddCommGrpCat.mono_iff_injective _).mp hmonoX hx
  have hepi : Epi ((T.map godementFunctor).g) := by
    rw [NatTrans.epi_iff_epi_app]
    intro V
    rw [AddCommGrpCat.epi_iff_surjective]
    obtain ⟨U⟩ := V
    intro t
    have hsurj (x : U) : Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((x : U) : X)).map T.g) := by
      have h : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((x : U) : X)).map T.g) :=
        (hT ((x : U) : X)).epi_g
      exact (AddCommGrpCat.epi_iff_surjective _).mp h
    refine ⟨fun x => (hsurj x (t x)).choose, ?_⟩
    funext x
    exact (hsurj x (t x)).choose_spec
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  rw [shortComplex_exact_iff_app]
  intro U
  rw [ShortComplex.ab_exact_iff_ker_le_range]
  intro x₂ hx₂
  have hx₂' : ((T.map godementFunctor).g.app (op U)) x₂ = 0 := AddMonoidHom.mem_ker.1 hx₂
  have hex (x : U) := (ShortComplex.ab_exact_iff_ker_le_range.mp (hT ((x : U) : X)).exact)
    (AddMonoidHom.mem_ker.2 (congrFun hx₂' x))
  refine AddMonoidHom.mem_range.2 ⟨fun x => (hex x).choose, ?_⟩
  funext x
  exact (hex x).choose_spec

/-- **Cible hard — la suite des étages est courte exacte à tout degré** :
pour une suite courte exacte `S` de préfaisceaux de groupes abéliens dont le
terme droit est séparé (`Mono (toGodement S.X₃)`), la suite
`0 → CⁿX₁ → CⁿX₂ → CⁿX₃ → 0` est courte exacte pour tout `n`. C'est l'énoncé
retiré du code compilé en Partie 100, **dans sa conclusion verbatim**, et
**sans** l'hypothèse `hres` (exactitude de la résolution du terme droit sur les
sections) : celle-ci est superflue, les exactitudes utilisées étant celles des
tiges, inconditionnelles. Preuve par récurrence forte : `n = 0` est la Partie 103,
`n = 1` la Partie 107 ; au cran `m + 2`, la suite des étages est l'image par `C⁰`
de la suite des conoyaux des différentielles au degré `m`
(`map_godementFunctor_cokernelMap`), courte exacte en chaque tige par le lemme
précédent (qui consomme les étages `m`, `m + 1` et, pour le relèvement, `m - 1`),
puis transportée par `C⁰` (`shortExact_map_godementFunctor_of_stalk`).

**Renvoi Stacks** — *partiel* : l'exactitude degreewise du complexe canonique de
Godement [God58, Chap. II §4.1] n'a pas d'énoncé nommé chez Stacks ; la moitié
« suite des conoyaux » est le Tag 010H (`shortExact_cokernelShortComplex`), et la
préservation par `C⁰` est le lemme tigue ci-dessus. -/
theorem shortExact_godementCanonicalObj {S : ShortComplex (X.Presheaf AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hsep : Mono (toGodement S.X₃)) (n : ℕ) :
    (ShortComplex.mk (godementCanonicalMap S.X₁ S.X₂ S.f n)
      (godementCanonicalMap S.X₂ S.X₃ S.g n)
      (godementCanonicalMap_comp_zero n)).ShortExact := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n, ih with
    | 0, _ => exact shortExact_godementCanonicalObj_zero hS
    | 1, _ => exact shortExact_godementCanonicalObj_one hS hsep
    | m + 2, ih =>
      rw [← map_godementFunctor_cokernelMap m]
      exact shortExact_map_godementFunctor_of_stalk (fun x₀ =>
        shortExact_stalk_cokernelMap_godementCanonicalD hS x₀ (fun k _ => ih k (by omega)))

end Grothendieck
