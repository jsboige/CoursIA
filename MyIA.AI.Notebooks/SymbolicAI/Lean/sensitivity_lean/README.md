# sensitivity_lean — Conjecture de sensibilité (Huang 2019)

> Série : [`SymbolicAI/Lean`](../README.md) · [`sensitivity_lean`](./)

Formalisation en Lean 4 du **théorème de sensibilité** (Sensitivity Theorem)
issu de l'analyse des fonctions booléennes — la borne de degré qui **résout la
conjecture de sensibilité** (ouverte depuis 1989/1992, établie par Hao Huang en
2019 via un argument combinatoire de quatre pages).

Mini-projet complet : **0 sorry, 0 axiome** au-delà des axiomes du cœur de Lean.

## Statut

- **Toolchain** : `v4.33.0` (migrée par #14773 ; depuis `v4.32.1`, point release soundness noyau, #11256 ; migrée depuis `v4.31.0-rc1` par #10997 ; Mathlib pin `db584cd6d46c92f209a44c0f1c829460d327499d`)
- **Sorry** : **0** — chaque preuve est close
- **Build** : `lake build Sensitivity` — SUCCESS (v4.33.0, #14773 ; 1975 jobs v4.32.0, #10997) ; `#print axioms Sensitivity.huang_degree_theorem` (+ `_en`) = `[propext, Classical.choice, Quot.sound]` — zéro `sorryAx`
- **Dépendances** : Mathlib4
- **Couverture i18n (EPIC #4980)** : lake entièrement bilingue FR/EN — la racine agrégatrice et ses modules `.lean` FR canoniques, chacun avec son sibling `*_en.lean` miroir sur `main` (`Sensitivity_en.lean`, `Sensitivity/Hypercube_en.lean`, `Sensitivity/VectorSpace_en.lean`, `Sensitivity/Operator_en.lean`, `Sensitivity/MainTheorem_en.lean`). Convention EPIC #4980 Option A : docstrings `/-- ... -/` et commentaires `-- ...` diffèrent entre FR et EN, signatures et preuves byte-identiques.

## Ce qui est formalisé

Pour une fonction booléenne `f : {0,1}^n → {0,1}`, trois mesures de complexité
sont reliées par la chaîne `s(f) ≤ bs(f) ≤ deg(f)` :

- **Sensibilité** `s(f)` : le maximum, sur les entrées `x`, du nombre de
  coordonnées `i` dont le flip `x ⊕ eᵢ` change `f(x)`.
- **Sensibilité par blocs** `bs(f)` : le nombre maximal de blocs *disjoints* de
  coordonnées pouvant chacun individuellement faire basculer `f`.
- **Degré** `deg(f)` : le degré de `f` vu comme polynôme réel multilinéaire.

*Les trois mesures de complexité d'une fonction booléenne, et la conjecture qui
les relie (résolue 2019) :*

```mermaid
flowchart LR
    S["s(f) — Sensibilité<br/>nb max de flips de bit<br/>changeant f(x)"]
    BS["bs(f) — Sensibilité par blocs<br/>nb max de blocs disjoints<br/>faisant basculer f"]
    DEG["deg(f) — Degré<br/>degré du polynôme réel<br/>multilinéaire de f"]
    CONJ["Conjecture de sensibilité<br/>(Nisan–Szegedy 1992)<br/>bs(f) ≤ s(f)² ?"]

    S -->|"trivial"| BS
    BS -->|"trivial"| DEG
    S -.->|"borne polynomiale ?<br/>(ouverte 1989–2019)"| CONJ
    CONJ -.->|"Huang 2019 : OUI"| BS
```

La **conjecture de sensibilité** (Nisan–Szegedy 1992, affinant Wegener 1989 et
Cook et al. 1986) demandait si `bs(f)` est polynomialement borné en `s(f)`. Huang
(2019) l'a établie positivement en prouvant le théorème du degré : **tout
sous-graphe induit du `n`-cube sur plus de la moitié de ses sommets contient un
sommet de degré `≥ √n`** (`huang_degree_theorem`, `MainTheorem.lean` L84). Le
corollaire est la borne quadratique `deg(f) ≤ s(f)²`, i.e. `bs(f) ≤ s(f)²`.

La preuve repose sur un argument spectral (`exists_eigenvalue`, L51) : une
matrice d'adjacence signée `Aₙ` de l'hypercube possède la valeur propre `√n`, et
le théorème d'intercalation de Cauchy force un sommet de haut degré dans tout
grand sous-graphe induit.

*L'argument spectral de Huang — comment une valeur propre force un sommet de haut
degré dans tout grand sous-graphe induit de l'hypercube (chaque arête = un
lemme de `MainTheorem.lean` / `Operator.lean`) :*

```mermaid
flowchart TD
    HC["Hypercube booléen Q n = Fin n → Bool<br/><i>adjacence = différer sur 1 bit</i>"]
    A["Matrice d'adjacence signée Aₙ<br/>opérateur f — Operator.lean"]
    EV["f² = n · id<br/>f_squared — valeur propre ±√n"]
    EIG["exists_eigenvalue (L51)<br/>Aₙ possède la valeur propre √n"]
    SUB["H ⊂ Q(m+1), Card H ≥ 2^m + 1<br/>plus de la moitié des sommets"]
    CI["Théorème d'intercalation de Cauchy<br/>sous-graphe induit force<br/>une grande valeur propre"]
    HD["huang_degree_theorem (L84)<br/>H contient un sommet de degré ≥ √n"]
    BOUND["Borne quadratique<br/>bs(f) ≤ deg(f) ≤ s(f)²"]

    HC --> A
    A --> EV
    EV --> EIG
    SUB --> CI
    EIG --> CI
    CI --> HD
    HD --> BOUND
```

## Modules

| Fichier | `_en` | Lignes | sorry | Contenu |
|---------|-------|-------:|------:|---------|
| `Sensitivity.lean` | `Sensitivity_en.lean` | 19 | 0 | Ombrelle d'import racine (imports-only) |
| `Sensitivity/Hypercube.lean` | `Hypercube_en.lean` | 124 | 0 | Hypercube booléen `Q n`, sommets, adjacence |
| `Sensitivity/VectorSpace.lean` | `VectorSpace_en.lean` | 132 | 0 | Espace vectoriel réel des fonctions booléennes, base `ℝ^{2^n}` |
| `Sensitivity/Operator.lean` | `Operator_en.lean` | 100 | 0 | Opérateurs de sensibilité et de sensibilité par blocs |
| `Sensitivity/MainTheorem.lean` | `MainTheorem_en.lean` | 135 | 0 | `exists_eigenvalue` (L51), `huang_degree_theorem` (L84) |

## Résultats clés

- **`huang_degree_theorem`** (`MainTheorem.lean` L84) — le résultat principal :
  pour `H : Set (Q m.succ)` avec `Card H ≥ 2^m + 1` (plus de la moitié des
  `2^{m+1}` sommets de `Q_{m+1}`), `H` contient un sommet de degré `≥ √(m+1)`.
- **`exists_eigenvalue`** (`MainTheorem.lean` L51) — le lemme spectral nourrissant
  le théorème du degré.
- Infrastructure complète hypercube + espace vectoriel + opérateurs (0 sorry).

## Croisement — Aaronson–Ambainis, le chaînon inverse

La conjecture d'**Aaronson–Ambainis** (2014), prouvée formellement et publiée le
06/11/2026 dans le dépôt
[`physical-superintelligence/aaronson-ambainis`](https://github.com/physical-superintelligence/aaronson-ambainis)
(Apache-2.0, commit `2a6ceae`), traite le **même objet** — une fonction bornée
sur le cube `{0,1}^N` — et referme la boucle dans l'autre sens : là où Huang
borne le degré par la sensibilité (`deg(f) ≤ s(f)²`), Aaronson–Ambainis impose
qu'un polynôme borné `0 ≤ p ≤ 1` de degré `d` et de variance `≥ ε` possède une
**variable influente** :

> `Inf_i[p] ≥ (8√15 / (125 π⁴)) · ε^{5/2} / d⁶ ≥ (ε/d)⁷`

Influences contre sensibilité, même cube, même vocabulaire Fourier.

Statut : **cité, non vendu** — la formalisation amont (`Conjecture.lean`, qui
n'importe que Mathlib, 0 sorry, vérifiée par deux noyaux indépendants et un
comparateur) n'est pas portée dans notre lac ; notre grain est la pédagogie et
la comparaison. Les pins coïncident (`v4.33.0`, Mathlib v4.33.0), ce qui rend
la lecture croisée des déclarations possible sans builder le dépôt amont.

Le carnet compagnon qui enseigne l'énoncé et la chaîne en 4 maillons à l'échelle
exécutable, avec le contrepoint Huang relu depuis ce lac :
`Complexity-06d-AaronsonAmbainis-VariableInfluente-Python.ipynb`, dans la série
[Complexity](../../../SciencesCalcul/Informatique/Complexity/README.md) (#25004).

## Notes

- La conjecture de sensibilité a été posée par Nisan et Szegedy (1992) et résolue
  par Hao Huang (*Induced subgraphs of hypercubes and a proof of the Sensitivity
  Conjecture*, Annals of Mathematics 190(3), 2019).
- Partie de la série de formalisation [`SymbolicAI/Lean`](../README.md).

## Build

```bash
# Depuis ce répertoire (WSL recommandé pour lake sous Windows)
lake build Sensitivity
```

## Voir aussi

- **[`SymbolicAI/Lean`](../README.md)** — index de la série parente
- **Carnet compagnon AA** :
  `Complexity-06d-AaronsonAmbainis-VariableInfluente-Python.ipynb`, dans la série
  [Complexity](../../../SciencesCalcul/Informatique/Complexity/README.md) —
  la conjecture d'Aaronson–Ambainis enseignée à l'échelle exécutable (#25004)
- Huang (2019), *Induced subgraphs of hypercubes and a proof of the Sensitivity
  Conjecture*, Ann. Math. 190(3).
- Nisan & Szegedy (1992), *On the degree of Boolean functions as real
  polynomials*, DIMACS.

## Conclusion

Ce mini-projet formalise en Lean 4 (0 `sorry`, 0 axiome au-delà du cœur de Lean)
la preuve qui **a résolu la conjecture de sensibilité** — ouverte depuis 1989/1992,
établie par Hao Huang en 2019 via un argument combinatoire de quatre pages. Toute
la chaîne `s(f) ≤ bs(f) ≤ deg(f)` et le théorème du degré de Huang sont clos.

### Ce qui est prouvé

Le résultat phare `huang_degree_theorem` (`MainTheorem.lean`) : tout sous-graphe
induit du `n`-cube sur plus de la moitié de ses sommets contient un sommet de
degré `≥ √n`. Le corollaire est la borne quadratique `deg(f) ≤ s(f)²`,
équivalentement `bs(f) ≤ s(f)²` — sensibilité et sensibilité par blocs sont
polynomialement liées, comme le demandait la conjecture. L'infrastructure
support (hypercube `Q n`, espace vectoriel réel des fonctions booléennes,
opérateurs de sensibilité / sensibilité par blocs) est entièrement construite.

### Pourquoi ça marche

L'argument est spectral (`exists_eigenvalue`) : une matrice d'adjacence signée
de l'hypercube possède la valeur propre `√n`, et le théorème d'intercalation de
Cauchy force un sommet de haut degré dans tout grand sous-graphe induit. La
formalisation porte ce squelette valeur propre / intercalation à travers Mathlib.

### Où aller ensuite

- **Source** : Huang (2019), *Induced subgraphs of hypercubes and a proof of the
  Sensitivity Conjecture*, Annals of Mathematics 190(3).
- **Contexte** : Nisan & Szegedy (1992), la conjecture telle que posée.
- **Série** : l'index de formalisation [`SymbolicAI/Lean`](../README.md).
