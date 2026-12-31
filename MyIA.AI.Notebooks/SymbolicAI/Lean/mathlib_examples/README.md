# Exemples Mathlib

Exemples d'utilisation basique de Mathlib pour la série SymbolicAI/Lean.

**Mathlib** est la bibliothèque mathématique unifiée de Lean 4 : un corpus
communautaire de définitions, de lemmes et — surtout pour l'apprenant — de
**tactiques d'automatisation**. Ce module minimal est le « smoke test » de
l'installation Mathlib : il ferme quatre buts représentatifs avec les tactiques
du quotidien (`ring`, `linarith`, `omega`, `rw`), confirmant que
`lake build MathLibExamples` compile contre une Mathlib fonctionnelle. C'est
aussi une première prise en main des automatiseurs de Lean avant d'aborder les
projets plus ambitieux (`calibration_lean`, `SciencesCalcul/Informatique/Automata/conway_lean`, `sensitivity_lean`).

## Statut

- **Toolchain** : v4.33.0
- **Compte de sorry** : 0
- **Build** : `lake build MathLibExamples` -- SUCCESS
- **Dépendances** : Mathlib4
- **Couverture i18n (EPIC #4980)** : lake entièrement bilingue FR/EN — `Basic.lean` FR canonique + sibling `Basic_en.lean` miroir sur `main` (PR #6664, 2026-07-15). Convention EPIC #4980 Option A : docstrings `/-- ... -/` et commentaires `-- ...` diffèrent entre FR et EN, signatures et preuves byte-identiques — vérifié par `scripts/lean/check_i18n_siblings.py` : **toutes les paires byte-identical, 0 drift, 0 orphan** (y compris les siblings d'`examples/` et ce module).

## Modules

| Fichier | `_en` | sorry | Description |
|---------|-------|-------|-------------|
| `MathLibExamples/Basic.lean` | `MathLibExamples/Basic_en.lean` | 0 | Patterns et exemples d'utilisation basique de Mathlib |
| [`MathLibExamples/ProofBridge.lean`](MathLibExamples/ProofBridge.lean) | [`MathLibExamples/ProofBridge_en.lean`](MathLibExamples/ProofBridge_en.lean) | 0 | Produits, sommes et preuves paramétriques après le jeu |
| [`MathLibExamples/WallpaperP4m.lean`](MathLibExamples/WallpaperP4m.lean) | [`MathLibExamples/WallpaperP4m_en.lean`](MathLibExamples/WallpaperP4m_en.lean) | 0 | Groupe ponctuel du pavage p4m — matrices des générateurs du moteur `scripts/symmetry/wallpaper.py` |
| [`MathLibExamples/LinearAlgebra.lean`](MathLibExamples/LinearAlgebra.lean) | [`MathLibExamples/LinearAlgebra_en.lean`](MathLibExamples/LinearAlgebra_en.lean) | 0 | La marche Axler — algèbre linéaire exécutable, paliers successifs |
| [`MathLibExamples/CartierMiller.lean`](MathLibExamples/CartierMiller.lean) | [`MathLibExamples/CartierMiller_en.lean`](MathLibExamples/CartierMiller_en.lean) | 0 | Certificat de télescopage, identité préfixe et identité du point de quart sous une récurrence locale ; base `j = 1728` via `WeierstrassCurve` |
| [`MathLibExamples/CartierMillerCoefficients.lean`](MathLibExamples/CartierMillerCoefficients.lean) | [`MathLibExamples/CartierMillerCoefficients_en.lean`](MathLibExamples/CartierMillerCoefficients_en.lean) | 0 | La suite binomiale du point de quart et sa récurrence à tout indice ; congruence en `ZMod p` pour tout premier `p ≡ 1 (mod 4)` |
| [`MathLibExamples/CartierMillerQuarterPoint.lean`](MathLibExamples/CartierMillerQuarterPoint.lean) | [`MathLibExamples/CartierMillerQuarterPoint_en.lean`](MathLibExamples/CartierMillerQuarterPoint_en.lean) | 0 | Le facteur `8⁻ⁿ` entre les deux énoncés du point de quart : `a_n · 8ⁿ = C(2n,n)`, l'équivalence sous `τ ≡ C(2n,n)`, et le contre-exemple chiffré `p = 97`, `n = 24` |
| [`MathLibExamples/CartierMillerTrace.lean`](MathLibExamples/CartierMillerTrace.lean) | [`MathLibExamples/CartierMillerTrace_en.lean`](MathLibExamples/CartierMillerTrace_en.lean) | 0 | La trace de Frobenius de la courbe `j = 1728` sur l'objet de Mathlib : comptage des points, `a_p = -∑ x, χ (x³ + x)`, et le cas chiffré `p = 97` calculé par le noyau |
| [`MathLibExamples/CartierMillerOperator.lean`](MathLibExamples/CartierMillerOperator.lean) | [`MathLibExamples/CartierMillerOperator_en.lean`](MathLibExamples/CartierMillerOperator_en.lean) | 0 | L'opérateur de Cartier sur `R[X]` : lecture des coefficients, linéarité, identité de descente `C(expand_p(f) · g) = f · C(g)`, et sa forme `C(fᵖ · g) = f · C(g)` sur `F_p` |
| [`MathLibExamples/CartierMillerSerre.lean`](MathLibExamples/CartierMillerSerre.lean) | [`MathLibExamples/CartierMillerSerre_en.lean`](MathLibExamples/CartierMillerSerre_en.lean) | 0 | La formule de Serre sur `j = 1728` : pour tout premier impair, le coefficient de `X^(p - 1)` dans `(X³ + X)^((p - 1) / 2)` est la trace de Frobenius dans `ZMod p` ; raccord à l'opérateur polynomial, cas `p = 97` ; congruence du coefficient binomial central `C(2n,n) ≡ a_p (mod p)` pour tout premier `p = 4n + 1`, et critère de coïncidence `a_n = a_p` |
| [`MathLibExamples/CartierMillerExceptional.lean`](MathLibExamples/CartierMillerExceptional.lean) | [`MathLibExamples/CartierMillerExceptional_en.lean`](MathLibExamples/CartierMillerExceptional_en.lean) | 0 | Le cas exceptionnel `τ = ±1` est vide sur `j = 1728` : `(0, 0)` est de 2-torsion, `#E(F_p)` et `a_p` sont pairs, donc `a_p ≠ ±1` |
| [`MathLibExamples/CartierMillerIdentity.lean`](MathLibExamples/CartierMillerIdentity.lean) | [`MathLibExamples/CartierMillerIdentity_en.lean`](MathLibExamples/CartierMillerIdentity_en.lean) | 0 | Réduction du scalaire de Cartier ↔ trace sur `j = 1728` : le scalaire de Cartier au degré `1`, celui de l'opérateur de [`CartierMillerOperator.lean`](MathLibExamples/CartierMillerOperator.lean), est l'opposée de la somme de caractère `∑ x, (x³ + x)^((p - 1) / 2)` ; descente le long du polynôme de la courbe, cas supersingulier `p ≡ 3 (mod 4)` et cas chiffré `p = 97` |
| [`MathLibExamples/CartierMillerSection.lean`](MathLibExamples/CartierMillerSection.lean) | [`MathLibExamples/CartierMillerSection_en.lean`](MathLibExamples/CartierMillerSection_en.lean) | 0 | L'opérateur de Cartier est une surjection scindée : section `f ↦ X · expand_p(f)`, noyau lu sur les coefficients, scindement direct `R[X] = ker C ⊕ X · expand_p(R[X])`, unique, et descente itérée sur `F_p` |

## Après le jeu : un premier module

Après les notions de types, fonctions, produits et sommes de `Lean-01` à
`Lean-06`, ouvrez [`ProofBridge.lean`](MathLibExamples/ProofBridge.lean).
Trois exercices corrigés y construisent une distribution, établissent ses
aller-retours et vérifient sa compatibilité avec des fonctions. Les deux
calculs de branches servent de témoins ; les théorèmes couvrent tous les types
et toutes les valeurs. Pour les modifier, copiez le module dans votre projet
Lean, puis comparez vos définitions et preuves aux corrections.

Dans ce répertoire, avec la toolchain du fichier `lean-toolchain` installée :

```sh
lake build MathLibExamples.ProofBridge MathLibExamples.ProofBridge_en
```

Ces cibles utilisent `Std` et ne demandent pas la compilation de tout Mathlib.
Elles constituent une étape vers un projet personnel, sans installer de nouveau
lake ni remplacer le parcours d'installation du jeu.

## La couche Cartier–Miller

Neuf modules prolongent la série sur un même objet, le point de quart
d'une courbe elliptique, puis le scalaire de Cartier de sa courbe `j = 1728`.
Ils se lisent dans cet ordre.

[`CartierMiller.lean`](MathLibExamples/CartierMiller.lean) déduit l'identité
préfixe et l'identité du point de quart d'une récurrence locale reçue en
hypothèse, puis construit la base `j = 1728` : courbe de Weierstrass et invariant
`j` établi formellement par `c₄^3 / Δ`.
[`CartierMillerCoefficients.lean`](MathLibExamples/CartierMillerCoefficients.lean)
construit ensuite la suite binomiale elle-même et prouve sa récurrence à tout
indice, dans un corps où `8` est inversible. Les identités deviennent alors des
théorèmes sur cette suite explicite, et la congruence du point de quart vaut en
`ZMod p` pour tout premier `p ≡ 1 (mod 4)`.
[`CartierMillerQuarterPoint.lean`](MathLibExamples/CartierMillerQuarterPoint.lean)
isole le seul terme qui sépare cette suite du coefficient central :
`a_n · 8ⁿ = C(2n,n)`. Sous la congruence corrigée `τ ≡ C(2n,n)`, l'énoncé du
manuscrit `τ ≡ a_n` équivaut à `8ⁿ ≡ 1` ou `C(2n,n) ≡ 0`. Son exemple chiffré
(`p = 97`, `n = 24`) en est le contre-exemple le plus net : `8²⁴ ≡ -1` et
`C(48,24) ≡ 18`, donc `a_24 ≡ 79 ≡ -18` — aucun `τ` ne porte les deux résidus.
[`CartierMillerTrace.lean`](MathLibExamples/CartierMillerTrace.lean) construit
enfin la trace de Frobenius elle-même, sur l'objet de Mathlib et non sur une
convention locale. Les points de `WeierstrassCurve.Affine.Point` de la courbe
`y² = x³ + x`, point à l'infini compris, ont le cardinal de l'équation ; d'où
`a_p = -∑ x, χ (x³ + x)` pour tout premier impair, et `a_p = 0` quand
`p ≡ 3 (mod 4)`. Son exemple chiffré est celui du manuscrit, `p = 97` : le noyau
calcule `a_97 = 18`, le résidu de la trace est donc `C(48,24) ≡ 18`, et non
`a_24 ≡ 79`.
[`CartierMillerOperator.lean`](MathLibExamples/CartierMillerOperator.lean)
définit l'opérateur qui donne son nom à la méthode, sur `R[X]` pour tout
semi-anneau commutatif `R` : `cartier` ne garde que les exposants congrus à
`1` modulo `p`, puis divise l'exposant par `p`. Son identité de descente
`C(expand_p(f) · g) = f · C(g)` (`cartier_expand_mul`) est combinatoire ; sur
`F_p`, `expand_p(f) = fᵖ`, d'où `C(fᵖ · g) = f · C(g)` (`cartier_pow_mul`).
[`CartierMillerSerre.lean`](MathLibExamples/CartierMillerSerre.lean) relie
cette trace à l'opérateur de Cartier. Pour tout premier impair, le coefficient
de `X^(p - 1)` dans `(X³ + X)^((p - 1) / 2)` est la trace de Frobenius dans
`ZMod p` (`serre_e1728`). La preuve écrit le caractère quadratique comme une
puissance, somme les monômes sur le corps, et utilise que `∑ x, x^m` est nulle
sauf lorsque `p - 1` divise `m`, où elle vaut `-1` pour `m ≠ 0` ; comme le degré
`3 (p - 1) / 2` reste sous `2 (p - 1)`, un seul exposant survit. Le même
coefficient est d'abord l'opposée de la somme des valeurs du polynôme sur
`ZMod p` (`scalaireCartierE1728_eq_neg_somme`), sans caractère quadratique ni
comptage de points ; il est ensuite le terme de degré `1` de l'image de
`X² (X³ + X)^((p - 1) / 2)` par `CartierMillerOperator.cartier`
(`scalaireCartierE1728_eq_cartier`). En `p = 97`, il vaut `18` : le module
transporte la trace déjà calculée par le noyau, sans recalcul du polynôme.
Le module établit aussi la congruence du coefficient binomial central. Pour tout
premier `p = 4n + 1`, le terme de degré `4n` de `(X³ + X)^(2n)` est `C(2n,n)`
(`coeff_pow_e1728`), donc `C(2n,n) ≡ a_p (mod p)` (`gauss_e1728`) et
`a_n · 8ⁿ ≡ a_p (mod p)` (`binomialSeq_mul_pow_eq_trace`). Il en déduit le
critère de coïncidence (`binomialSeq_eq_trace_iff`) : `a_n = a_p` dans `ZMod p`
si et seulement si `8ⁿ = 1` modulo `p` ou la trace est nulle.
[`CartierMillerExceptional.lean`](MathLibExamples/CartierMillerExceptional.lean)
ferme, pour cette courbe, le cas exceptionnel laissé ouvert par le manuscrit :
le point `(0, 0)` est de `2`-torsion, donc `#E(F_p)` et `a_p` sont pairs pour
tout premier impair, et `a_p` n'est jamais `±1` (`exceptional_case_vacuous`).
[`CartierMillerIdentity.lean`](MathLibExamples/CartierMillerIdentity.lean)
réduit enfin le scalaire de Cartier au degré `1` à la somme de caractère
`∑ x, (x³ + x)^((p - 1) / 2)` (`cartier_scalaire_eq_sommeCaractere`), pour tout
premier impair et sans compter de point : le scalaire est le coefficient de
`X^(p - 1)`, ce coefficient est l'opposée de la somme des valeurs, et la somme
de caractère est l'opposée de la trace de Frobenius
(`sommeCaractereE1728_eq_neg_trace`). Le module prouve aussi la descente de
Cartier le long du polynôme de la courbe, et en déduit la nullité du scalaire
quand `p ≡ 3 (mod 4)` ; l'identité explicite du manuscrit, sur une courbe
générale, y reste énoncée sans preuve.
[`CartierMillerSection.lean`](MathLibExamples/CartierMillerSection.lean)
revient à l'opérateur seul, sans courbe ni trace, et le lit comme application
linéaire. De la seule définition `C(f).coeff k = f.coeff (p * k + 1)`, il tire
que `C` est surjective, de section `f ↦ X · expand_p(f)`
(`cartier_X_mul_expand`, `cartier_surjective`), que son noyau s'écrit sur les
coefficients (`cartier_eq_zero_iff`), et que le scindement
`R[X] = ker C ⊕ X · expand_p(R[X])` existe et est unique
(`cartier_split_exists`, `cartier_split_unique`). La projection associée est
idempotente (`section_idempotent`) ; sur `F_p`, l'exposant descend d'un cran
à chaque passage (`cartier_X_pow_pow_mul`), et sur les polynômes de degré
`< p`, `C(f)` est le monôme `C (f.coeff 1)` (`cartier_of_natDegree_lt`).

Ce que la couche **ne** prouve pas, et qu'il ne faut pas y lire : l'identification
de la somme des coefficients à l'évaluation de Cartier–Miller, et, au-delà de la
base de Weierstrass, du comptage des points et des congruences de
`CartierMillerSerre`, tout énoncé sur les courbes elliptiques. La trace est
construite et calculée en `p = 97`, et sa congruence avec `C(2n,n)` vaut pour tout
premier `p = 4n + 1` (`gauss_e1728`). Ce qui demande la théorie de la
multiplication complexe, absente de Mathlib, est la **valeur entière** de la trace
(`a_p = 2u` pour `p = u² + v²`). L'égalité `a_n = a_p` n'est pas un théorème
général : elle vaut exactement quand `8ⁿ = 1` modulo `p` ou que la trace est nulle
(`binomialSeq_eq_trace_iff`), et elle est fausse à `p = 97`. Le module
`CartierMillerSerre` ne construit pas l'action géométrique de Cartier sur les
différentielles — le scalaire de `dx / y` y est représenté par un coefficient
polynomial — et ne prouve ni la formule générale de Serre, ni le cas exceptionnel
`τ = χ`, ni l'identité explicite du manuscrit sur une courbe générale. Le module
`CartierMillerSection` n'ajoute rien à cette liste : il scinde `R[X]` sous
l'opérateur, il n'identifie pas `C` à l'évaluation de Cartier–Miller du
manuscrit, n'établit pas la borne `O(log p)` sur le nombre de descentes, et ne
prouve aucun énoncé de théorie des courbes. Les énoncés sont transcrits des
transcriptions du dépôt d'un manuscrit de travail non révisé par les pairs ;
l'oracle numérique de `scripts/cartier_miller/` corrobore les calculs par
l'exécution, il ne les prouve pas.

```sh
lake build MathLibExamples.CartierMillerCoefficients MathLibExamples.CartierMillerCoefficients_en
lake build MathLibExamples.CartierMillerQuarterPoint MathLibExamples.CartierMillerQuarterPoint_en
lake build MathLibExamples.CartierMillerTrace MathLibExamples.CartierMillerTrace_en
lake build MathLibExamples.CartierMillerOperator MathLibExamples.CartierMillerOperator_en
lake build MathLibExamples.CartierMillerSerre MathLibExamples.CartierMillerSerre_en
lake build MathLibExamples.CartierMillerExceptional MathLibExamples.CartierMillerExceptional_en
lake build MathLibExamples.CartierMillerIdentity MathLibExamples.CartierMillerIdentity_en
lake build MathLibExamples.CartierMillerSection MathLibExamples.CartierMillerSection_en
```

Les seize cibles importent Mathlib, comme `Basic.lean`.

## Résultats clés

- Illustre les tactiques Mathlib courantes et les schémas de preuve
- Sert de référence aux étudiants apprenant Lean 4 avec Mathlib

## Concepts clés

Les quatre exemples de [`MathLibExamples/Basic.lean`](MathLibExamples/Basic.lean)
introduisent les automatiseurs les plus utilisés en Lean 4 :

| Tactique | Rôle | Exemple `Basic.lean` |
|----------|------|----------------------|
| `ring` | Identités d'anneau commutatif (développer / factoriser) | `(a + b)^2 = a^2 + 2*a*b + b^2` sur `ℤ` |
| `linarith` | Inégalités linéaires par combinaison (ici sur `ℚ`) | `x ≤ 3*y ∧ y ≤ 1 → x ≤ 3` |
| `omega` | Arithmétique de Presburger sur `ℕ`/`ℤ` (Lean core depuis v4.30) | `n < n + 1` sur `ℕ` |
| `rw` + `ring` | Substituer des égalités d'hypothèses, puis clôture algébrique | `a = b ∧ b = c → a + a = 2*c` sur `ℤ` |

Ces quatre tactiques couvrent une large part des buts « calculatoires »
rencontrés en pratique : `ring` pour l'algèbre, `linarith` et `omega` pour les
inégalités et l'arithmétique entière, `rw` pour réécrire par égalité
d'hypothèses. Savoir laquelle invoquer est la première compétence tactique en
Lean, et ce module est le terrain d'entraînement minimal pour l'acquérir.

## Notes

- **Rôle assumé : smoke-test, environnement de validation, et — depuis Lean-44 —
  un module consommé** : ce lake vérifie que la toolchain et Mathlib résolvent
  les quatre automatiseurs du quotidien ; `Lean-26-Munkres-Tribute-Lean.ipynb` s'en
  sert comme **environnement d'exécution** du kernel `lean4-wsl` (résolution des
  olean Mathlib), sans consommer son contenu ;
  `Lean-44-Trace-Frobenius-1728-Lean.ipynb` est le **premier carnet à en importer
  un module** (`import MathLibExamples.CartierMillerTrace`). Le carnet vit dans le
  dossier de la série `SymbolicAI/Lean/`, un niveau au-dessus du lake : la
  doctrine des lakes (R1 — le site suit le consommateur) place le lake dans le
  dossier de la série dont les carnets l'importent, jamais l'inverse.
- Partie de la série pédagogique SymbolicAI/Lean

## Conclusion

Un **lake de référence** avec un smoke-test minimal de schémas d'utilisation basique de Mathlib
(`MathLibExamples/Basic.lean`, 0 `sorry`, `lake build MathLibExamples` SUCCESS) :
un **smoke-test** de l'installation Mathlib — et l'environnement d'exécution
Mathlib du kernel `lean4-wsl` pour Lean-26. Depuis Lean-44, il est aussi le
support d'une couche consommée : la trace de Frobenius de la courbe `j = 1728`
est exposée par `Lean-44-Trace-Frobenius-1728-Lean.ipynb`, premier carnet à
importer un module du lake. Il reste volontairement minimal : un point de départ
pour les étudiants, pas un aperçu exhaustif.

### Où aller ensuite

- **Prise en main Mathlib côté notebook** : `Lean-06-Mathlib-Essentials-Lean.ipynb`
  (tactiques exercées sur Mathlib importé directement) et
  `Lean-26-Munkres-Tribute-Lean.ipynb` (cours 18.901 de Munkres, exécuté sur ce lake).
- **La couche Cartier–Miller exposée** : `Lean-44-Trace-Frobenius-1728-Lean.ipynb`
  importe `MathLibExamples.CartierMillerTrace` et la déroule de bout en bout —
  comptage des points, identité `a_p = -∑ x, χ (x³ + x)`, cas supersingulier,
  exemple `p = 97` du manuscrit.
- **Projets Lean plus complets** : [`calibration_lean/`](../calibration_lean/),
  [`conway_lean/`](../../../SciencesCalcul/Informatique/Automata/conway_lean/), [`sensitivity_lean/`](../sensitivity_lean/)
  — projets Lean de production bâtis sur Mathlib.
