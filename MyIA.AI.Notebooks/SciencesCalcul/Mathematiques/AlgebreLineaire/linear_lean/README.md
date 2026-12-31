# linear_lean — les marches d'Axler (Fille 3.1, Epic Origami #24838)

Lake Lean 4 portant le socle d'algèbre linéaire de *Linear Algebra Done
Right* (Sheldon Axler, 4e éd., Springer 2024), écrit en **marches `.lean`** —
l'Epic #24838 sanctionne « `.lean` quand c'est possible » (veto notebooks du
2026-11-03, levé le 2026-11-12 par #26129).

## Source, licence, archivage

- **Source unique** : Axler, *Linear Algebra Done Right*, 4e éd., Springer
  2024, **CC BY-NC 4.0**, version du 30 octobre 2026. Copie archivée au
  gisement partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Pedagogie-Proves\`
  (règle `bibliography-hygiene` : chaque énoncé est écrit depuis la copie
  archivée, jamais de mémoire).
- **Aucune ligne recopiée** des compagnons (`rkirov/linear-algebra-done-right-lean`,
  Apache-2.0 déclaré dans son README amont ; `blanketism/Axler-Solutions`, CC BY 4.0
  déclarée dans son README amont) : consultés uniquement pour comparer les progressions,
  jamais vendues.
- Le lake distille **l'ordre** d'Axler (déterminants rejetés au chapitre 9),
  pas son texte : les définitions sont portées par les organes natifs de
  Mathlib, déclarées et citées.

## Structure (chapitres 1 à 7)

| Module | Contenu | Numéros Axler |
| --- | --- | --- |
| `Linear/EspacesVectoriels.lean` | scalaires et vecteur nul, sommes, sommes directes | 1.31, 1.32, 1.44, 1.45 |
| `Linear/DimensionFinie.lean` | familles libres, bases, dimension finie, Grassmann | 2.19, 2.22, 2.28, 2.33, 2.35, 2.37-2.43 |
| `Linear/ApplicationsLineaires.lean` | applications linéaires, noyau, image, théorème fondamental 3.21, inversibilité, isomorphismes | 3.A, 3.B, 3.D |
| `Linear/Matrices.lean` | matrices, matrice d'une application linéaire, produit matriciel, rang, transposée | 3.C (3.29-3.58) |
| `Linear/ProduitsQuotients.lean` | produits et quotients d'espaces vectoriels, application induite | 3.E (3.87-3.107) |
| `Linear/Dualite.lean` | espace dual, base duale, application duale, annihilateur, matrice de l'application duale | 3.F (3.110-3.133) |
| `Linear/Polynomes.lean` | facteur linéaire et zéro, nombre de zéros, division, factorisations sur `ℂ` et sur `ℝ` | 4.6, 4.8, 4.9, 4.12-4.16 |
| `Linear/Eigenvalues.lean` | sous-espaces invariants, valeurs et vecteurs propres, existence sur `ℂ`, polynôme minimal | 5.1, 5.2, 5.5, 5.8, 5.11, 5.12, 5.15-5.19, 5.22, 5.27 |
| `Linear/ProduitScalaire.lean` | produit scalaire dans la convention d'Axler, norme, orthogonalité, Cauchy–Schwarz, familles orthonormées | 6.2, 6.6-6.14, 6.17, 6.21, 6.22 |
| `Linear/OperateursProduitScalaire.lean` | adjoint, opérateurs auto-adjoints et normaux, théorème spectral, trois exemples, opérateurs positifs, isométries et unitaires, valeurs singulières, normes d'opérateurs, norme = racine de la plus grande valeur propre de `T* ∘ₗ T` | 7.1, 7.5, 7.6, 7.9, 7.10, 7.12, 7.14, 7.16, 7.18-7.23, 7.26, 7.27, 7.29, 7.30, 7.31 (sens (c) ⇒ (a)), 7.33, 7.34, 7.38 (sens (a) ⇒ (b) et (f) ⇒ (a)), 7.43, 7.44, 7.49 ((a) ⇔ (b) ⇔ (c)), 7.51, 7.53 ((a) ⇔ (b)), 7.64 (b), 7.65, 7.68 (a), 7.69 (sens direct), exercice 7E.2, 7.70, 7.86, exercices 7F.1 et 7F.5, 7.82, 7.84, 7.85 |
| `Linear.lean` | agrégateur racine | — |

Les compagnons `LINEAR-01` (chapitres 1-2) et `LINEAR-02` (applications
linéaires) existent ; le compagnon sur les polynômes reste à écrire et à
exécuter. Restent à écrire en Lean : la fin des chapitres 5 et 6
(diagonalisation, Gram–Schmidt, projections), l'autre direction de 7.31 et les
sections 7C à 7F (opérateurs positifs, isométries, valeurs singulières), puis
les chapitres 8 et 9 (sous-espaces propres généralisés, formes multilinéaires et
déterminants).

## Correspondance Axler → Mathlib

| Axler | Mathlib |
| --- | --- |
| 𝔽 = ℝ ou ℂ (1.6) | `K` corps quelconque |
| espace vectoriel (1.20) | `AddCommGroup V` + `Module K V` |
| sous-espace (1.33) | `Submodule K V` |
| somme de sous-espaces (1.36) | `U ⊔ W` (`Submodule.mem_sup`) |
| somme directe (1.41) | `IsCompl U W` |
| envergement (2.4) | `span` |
| famille libre (2.15) | `LinearIndependent` |
| base (2.26) | `Basis` |
| dimension (2.35) | `finrank` |
| matrice m×n (3.29) | `Matrix m n K` |
| matrice ℳ(T) d'une application linéaire (3.31) | `LinearMap.toMatrix` |
| produit matriciel (3.41) | `Matrix.mul` |
| rang, rang des colonnes, rang des lignes (3.52) | `Matrix.rank` (`Matrix.rank_eq_finrank_span_cols`, `Matrix.rank_eq_finrank_span_row`) |
| transposée (3.54) | `Matrix.transpose` |
| dimension d'un produit (3.92, cas de deux espaces) | `Module.finrank_prod` |
| somme directe de deux sous-espaces (3.93-3.94, cas de deux espaces) | `Disjoint p q`, `Submodule.finrank_sup_add_finrank_inf_eq` |
| égalité de deux translatés (3.101) | `Submodule.Quotient.eq` |
| espace quotient et application quotient (3.99, 3.103-3.104) | `V ⧸ p`, `Module K (V ⧸ p)`, `Submodule.mkQ` |
| dimension du quotient (3.105) | `Submodule.finrank_quotient_add_finrank` |
| application induite sur le quotient (3.106-3.107) | `Submodule.liftQ`, `Submodule.liftQ_apply`, `LinearEquiv.ofBijective` |
| un facteur `X - C a` donne le zéro `a` (4.6, sens « facteur ⇒ zéro ») | `Polynomial.eval_mul`, `Polynomial.eval_sub` |
| zéro si et seulement si facteur (4.6, énoncé complet) | `Polynomial.dvd_iff_isRoot` (non extrait) |

Chaque théorème du lake cite son numéro Axler en docstring et délègue à
l'organe Mathlib (`smul_zero`, `Submodule.exists_isCompl`,
`finrank_span_eq_card`,
`Submodule.eq_top_of_finrank_eq`, `Submodule.finrank_sup_add_finrank_inf_eq`,
…). Seule exception de méthode : 2.42 est prouvé par l'argument d'application
linéaire (rang + noyau) qui annonce le chapitre 3 — signalé dans sa
docstring.

## sorry

Les **exercices** sont des sorry-cibles documentées (mandat user 2026-11-03) :
énoncés sous numéro Axler, docstring `Cible prover : <niveau> — <tenté>`,
jamais certifiées.

- `exercice_1B_3` (existence + unicité d'un antécédent par dilatation) ;
- `exercice_2A_13` (familles translatées dépendantes) ;
- `exercice_2C_12` (dim 8 = 3 + 5, supplémentaires) ;
- `exercice_2C_13` (dim 9, deux sous-espaces de dim 5 s'intersectent) ;
- `exercice_3C_5` (formes matricielles d'une application linéaire : bases
  rendant la matrice diagonale à `dim range T` uns) ;
- `exercice_3C_16` (rang 1 ssi la matrice est un produit extérieur `c dᵀ`) ;
- `exercice_3C_17` (équivalence des caractérisations de l'injectivité par
  les colonnes et les lignes de ℳ(T)).

**Compte** : 7 `sorry` distincts (mode `real`), mesuré par
`python scripts/lean/count_code_sorry.py --json` (champ
`distinct_code_sorry`) — baseline CI `7` dans `scripts/lean/ci_lakes.json`.
Les théorèmes du texte (tous les numéros ci-dessus) sont délégués ou prouvés,
zéro sorry.

## i18n

Cette tranche est **FR seule** (docstrings français, convention #4980) ;
les jumeaux `_en` sont une tranche suivante — l'absence de sibling n'est pas
un gap tant que la tranche n'est pas déclarée (organ
`scripts/lean/check_i18n_siblings.py`).

## CI

Lake déclaré dans `scripts/lean/ci_lakes.json` (`linear`,
`sorry-baseline: "7"`, `sorry-filter-mode: "real"`) et câblé dans la matrice
`lean-ci-matrix.yml` (chemins du répertoire, blocs push + PR).

## Build local

```bash
cd MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean
lake exe cache get   # ou copie du .lake d'un lake frère au même pin v4.33.0
lake build
```

Toolchain `leanprover/lean4:v4.33.0`, Mathlib `v4.33.0` (même pin que le
reste du parc, cf. `LEAN_INVENTORY.md`). En WSL, build **borné**
(`systemd-run --scope -p MemoryMax=…`, parallélisme bridé — mandat user
29/10) ; sous WDAC, réutiliser le `.lake` d'un lake frère binairement
compatible.
