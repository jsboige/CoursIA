<!-- CATALOG-STATUS
series: SymbolicAI-SMT-Z3API
pedagogical_count: 0
breakdown: 
maturity: 
-->

# Série Z3-Python - Résolution de contraintes SMT en Python

[← SMT](../README.md) | [Z3 C# (Z3.Linq) →](../Z3-Linq2Z3/README.md)

## Le carnet 02, à la fois cours et service web

Le carnet [Sudoku](Z3-02-Sudoku-Python.ipynb) se lit et s'exécute comme les autres : les sections 1 à 3 posent le modèle déclaratif (`Int`, domaine 1-9, `Distinct` par ligne, colonne et bloc) et les exercices. Sa **section 4** place ce même modèle derrière une API HTTP — c'est le fichier que sert le [gateway Kernel Gateway](gateway/README.md), et non un second carnet à maintenir en phase.

| Usage | Commande | Ce qu'on obtient |
|---|---|---|
| Cours | Jupyter sur le carnet, ou `papermill Z3-02-Sudoku-Python.ipynb` | le carnet exécuté avec ses sorties ; la cellule d'endpoint affiche la démonstration locale et la compare au solveur de la section 2 |
| Service | `pip install -r gateway/requirements.txt`, puis `python gateway/run_gateway.py` | `POST http://localhost:8899/sudoku/solve` avec `{"puzzle": "<81 caractères, 0 ou . pour vide>"}` |

Contrat complet (`sat` / `unsat` / `invalid`, `time_ms`, cas d'erreur) : section 4 du carnet [Sudoku](Z3-02-Sudoku-Python.ipynb). Démarrage et rejeu des cas de panne : [`gateway/README.md`](gateway/README.md).

## Ouverture — ce que cette série enseigne (Découverte)

L'API z3-py expose l'intégralité du solveur Z3 en Python — `Solver`, `Optimize`, tactiques, théories `BitVec`/`Array`/`String`. Série canonique : les notebooks Python principaux (z3-solver + matplotlib) couvrent la satisfaction de contraintes, l'optimisation avancée, l'ordonnancement combinatoire, les énigmes logiques (CSP), l'arithmétique symbolique (cryptarithmes), la coloration de graphe (NP-complet), l'arithmétique réelle exacte (irrationnels algébriques), l'explication de l'insatisfiabilité (UNSAT cores), l'arithmétique machine bornée (bit-vectors, débordement), la modélisation de grilles 2D (tableaux imbriqués, carrés latins et magiques), l'optimisation réaliste d'un meal-planner hebdomadaire (matrice booléenne `jours × plats`), la théorie générale des tableaux (`Select`/`Store` et axiomes de McCarthy), la comparaison des modes de résolution d'un même Sudoku (`Array` vs `Constants`), la vérification appliquée d'un programme contre deux contrats SMT — contrat faible (conservation et plafonds) contre contrat fort (service dans l'ordre de priorité) — et le pont déclaratif avec la série sœur Z3.Linq (C#) ; les twins C# .NET (notebooks 01ᶜˢ à 06ᶜˢ, 08ᶜˢ, 09ᶜˢ, 10ᶜˢ, 11ᶜˢ, 12ᶜˢ, 13ᶜˢ, 13bᶜˢ, 14ᶜˢ, 15ᶜˢ, 16ᶜˢ, 16bᶜˢ, 16cᶜˢ, 16dᶜˢ, 16eᶜˢ, 17ᶜˢ, 18ᶜˢ, 19ᶜˢ et 20ᶜˢ) assurent la parité langage ; les compagnons Meal-Planner (16b à 16e, statut BETA) étendent le module 16 sur un corpus réel (Ciqual ANSES 2025 × RecipeML).

**À qui s'adresse cette série** : étudiants en IA, développeurs Python souhaitant découvrir la programmation par contraintes, et tout curieux voulant comprendre comment exprimer un problème non pas comme un algorithme de résolution, mais comme un ensemble de contraintes que le solveur satisfait automatiquement. Aucun prérequis en logique formelle n'est supposé : les notebooks partent de la syntaxe de base de z3-py pour monter progressivement vers l'optimisation et la modélisation de problèmes combinatoires.

## Comment lire ce README (Découverte)

Ce README suit la [signalétique de lecture du dépôt](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : un parcours principal pour comprendre, des paliers d'approfondissement pour aller plus loin.

- **Numéros nus au parcours, lettres en approfondissement** : les carnets numérotés sans lettre (`01` à `06` puis `08` à `21` — la série ne comporte pas de `07`) forment le parcours principal ; les suffixes en lettres (`01b`, `13b`, `16b` à `16e`) sont des compagnons regroupés sous « [Approfondissements](#approfondissements-découverte) », jamais des étapes obligatoires du parcours. Le numéro `07` n'a jamais été attribué à un carnet (vérifié dans l'historique : aucun `Z3-07` n'y a jamais été commité) : le parcours passe de `06` à `08` sans lacune à combler, et aucun sujet de l'index chapitré ne lui correspond.
- **« jumeau [C#] »** : le même notebook rejoué en .NET via le binding `Microsoft.Z3` (NuGet) — même moteur Z3, autre langage. Les twins portent le numéro du notebook Python suivi de l'exposant `ᶜˢ`.
- **Statuts** : tout notebook du parcours est PRODUCTION, sauf mention inline « **(BETA)** » ; les compagnons d'approfondissement sont signalés dans leur palier.

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|---------------------|--------|------------------|
| 01 | [Introduction](Z3-01-Introduction-Python.ipynb) — jumeau [C#](Z3-01-Introduction-CSharp.ipynb) · [Rust](Z3-01-Introduction-Rust.ipynb) | `Solver`, `Int`/`Bool`/`Real`, sat/unsat, `Optimize` | Découverte | [Autour de 01](#autour-de-01) |
| 02 | [Sudoku](Z3-02-Sudoku-Python.ipynb) — jumeau [C#](Z3-02-Sudoku-CSharp.ipynb) | Sudoku comme CSP, `Distinct`, visualisation matplotlib | Découverte | — |
| 03 | [Tactiques et théories](Z3-03-Tactics-Python.ipynb) — jumeau [C#](Z3-03-Tactics-CSharp.ipynb) · [Rust](Z3-03-Tactics-Rust.ipynb) | `Tactic`, `BitVec`, `Array` | Découverte | — |
| 04 | [Chaînes et expressions régulières](Z3-04-Strings-Regex-Python.ipynb) — jumeau [C#](Z3-04-Strings-Regex-CSharp.ipynb) | `String`, `Re` (théorie des chaînes Z3) | Découverte | — |
| 05 | [Quantificateurs et preuves](Z3-05-Quantifiers-Proofs-Python.ipynb) — jumeau [C#](Z3-05-Quantifiers-Proofs-CSharp.ipynb) | `ForAll`, `Exists`, preuves par réfutation, `unknown` | Découverte | — |
| 06 | [Optimisation avancée](Z3-06-Advanced-Optimization-Python.ipynb) — jumeau [C#](Z3-06-Advanced-Optimization-CSharp.ipynb) | Pareto, objectifs multiples, `Optimize` hiérarchique, MaxSAT | Découverte | — |
| 08 | [Ordonnancement (Job-Shop Scheduling)](Z3-08-Ordonnancement-Python.ipynb) — jumeau [C#](Z3-08-Ordonnancement-CSharp.ipynb) · [jumeau Rust](Z3-08-Ordonnancement-Rust.ipynb) | `Optimize.minimize`, contrainte disjonctive `Or(...)`, makespan minimal, diagramme de Gantt | Découverte | — |
| 09 | [L'énigme d'Einstein (Zebra puzzle)](Z3-09-Enigme-Einstein-Python.ipynb) — jumeau [C#](Z3-09-Enigme-Einstein-CSharp.ipynb) · [jumeau Rust](Z3-09-Enigme-Einstein-Rust.ipynb) | Encodage par position, `Distinct`, adjacences, satisfiabilité vs optimisation, unicité prouvée | Découverte | — |
| 10 | [Cryptarithmes (SEND + MORE = MONEY)](Z3-10-Cryptarithmetic-Python.ipynb) — jumeau [C#](Z3-10-Cryptarithmetic-CSharp.ipynb) · [Rust](Z3-10-Cryptarithmetic-Rust.ipynb) | `Int`, `Distinct`, équation positionnelle, propagation vs brute force, retenues déduites | Découverte | — |
| 11 | [Coloration de graphe (Petersen)](Z3-11-Graph-Coloring-Python.ipynb) — jumeau [C#](Z3-11-Graph-Coloring-CSharp.ipynb) · [jumeau Rust](Z3-11-Graph-Coloring-Rust.ipynb) | `Int` par sommet, contraintes d'arêtes `!=`, recherche linéaire du nombre chromatique, `unsat` = preuve d'optimalité, rendu SVG statique de la coloration | Découverte | — |
| 12 | [Arithmétique réelle](Z3-12-Real-Arithmetic-Python.ipynb) — jumeau [C#](Z3-12-Real-Arithmetic-CSharp.ipynb) · [jumeau Rust](Z3-12-Real-Arithmetic-Rust.ipynb) | Théorie `Real`, solution rationnelle exacte, irrationnel algébrique (racine de 2 comme `root-obj`), preuve d'absence sur R (`unsat`) | Découverte | — |
| 13 | [UNSAT cores](Z3-13-UnsatCores-Python.ipynb) — jumeau [C#](Z3-13-UnsatCores-CSharp.ipynb) · [jumeau Rust](Z3-13-UnsatCores-Rust.ipynb) | `assert_and_track`, `unsat_core()`, noyau minimal d'insatisfiabilité, diagnostic des contraintes conflictuelles — le jumeau Rust rejoue la même démonstration par le crate `z3` (`assert_and_track` + `get_unsat_core`) | Découverte | [Autour de 13](#autour-de-13) |
| 14 | [Bit-vectors](Z3-14-BitVectors-Overflow-Python.ipynb) — jumeau [C#](Z3-14-BitVectors-Overflow-CSharp.ipynb) · [Rust](Z3-14-BitVectors-Overflow-Rust.ipynb) | Théorie `BitVec`, débordement arithmétique (`ULT`/`UGE`), preuve d'inévitabilité/sécurité, extraction de champ bit-à-bit | Découverte | — |
| 15 | [Tableaux imbriqués et grilles 2D](Z3-15-Nested-Arrays-2D-Python.ipynb) — jumeau [C#](Z3-15-Nested-Arrays-2D-CSharp.ipynb) · [Rust](Z3-15-Nested-Arrays-2D-Rust.ipynb) | Grille 2D déclarative (`Distinct`/`Sum`) vs brute (`Array` de `Array`, `Store`/`Select`), carré latin, Sudoku 4×4, carré magique | Découverte | — |
| 16 | [Meal-Planner déclaratif](Z3-16-Meal-Planner-Python.ipynb) — jumeau [C#](Z3-16-Meal-Planner-CSharp.ipynb) | Menu équilibré (index / énumération / booléen), `Optimize.minimize` du coût, plan hebdomadaire matriciel `jours × plats` vs glouton | Découverte | [Autour de 16](#autour-de-16) |
| 17 | [Théorie des tableaux](Z3-17-Array-Theory-Python.ipynb) — jumeau [C#](Z3-17-Array-Theory-CSharp.ipynb) · [jumeau Rust](Z3-17-Array-Theory-Rust.ipynb) | `Array` sort, `Select`/`Store`, axiomes de McCarthy (read-over-write) vérifiés comme théorèmes, tableau trié / égalité de tableaux | Découverte | — |
| 18 | [Sudoku 4×4 : modes Array vs Constants](Z3-18-Sudoku-Modes-Python.ipynb) — jumeau [C#](Z3-18-Sudoku-Modes-CSharp.ipynb) · [jumeau Rust](Z3-18-Sudoku-Modes-Rust.ipynb) | Même Sudoku 4×4 encodé deux fois (variables `Int` par cellule vs `Array(Int, Int)`), comparaison des deux modes d'encodage | Découverte | — |
| 19 | [Optimisation multi-objectif (lex/Pareto/weighted)](Z3-19-Optimization-Lexicographic-Python.ipynb) — jumeau [C#](Z3-19-Optimization-Lexicographic-CSharp.ipynb) · [jumeau Rust](Z3-19-Optimization-Lexicographic-Rust.ipynb) | Comparaison des trois stratégies d'arbitrage (lexicographique, front de Pareto énuméré, somme pondérée avec sweep) sur 3 projets jouet (coût/impact) | Découverte | — |
| 20 | [Machine de Gödel](Z3-20-Machine-de-Goedel-Python.ipynb) **(BETA)** — jumeau [C#](Z3-20-Machine-de-Goedel-CSharp.ipynb) | Auto-réécriture sur preuve (Schmidhuber 2006) : théorème cible prouvé par réfutation sous axiomes d'environnement, optimalité globale contre une machine gloutonne, prix d'une amélioration non prouvable (contre-exemple Z3), coût du temps de preuve (`rlimit`) | Découverte | — |
| 21 | [Vérification appliquée : contrat faible vs priorité](Z3-21-Verification-Appliquee-Contrat-Faible-Python.ipynb) | Un contrat trop faible valide un mauvais programme : exigence et ambiguïtés tranchées, domaine fini, deux contrats SMT, fonction générée réelle (prompt, réponse et coût archivés), mutant déterministe qui viole la priorité, témoin Z3 rejoué sur le code, confrontation à une énumération exhaustive indépendante, divergence d'encodage détectée, réparation et rejeu, distinction SAT / UNSAT dans le domaine déclaré / `unknown` (`rlimit`) | Découverte | — |

> **Les jumeaux C#** : les notebooks 01 à 06, le 08, le 09, le 10, le 11, le 12, le 13, le 13b, le 14, le 15, le 16, les compagnons 16b, 16c, 16d et 16e, le 17, le 18, le 19 et le 20 existent chacun en version .NET (`Z3-01-Introduction-CSharp.ipynb`, …), accessibles directement depuis la colonne *Notebook* ci-dessus. Chaque jumeau rejoue le parcours du notebook Python via le binding `Microsoft.Z3` (NuGet) — même moteur Z3, autre langage — et se repère au suffixe `CSharp` du fichier et à l'exposant `ᶜˢ` (01ᶜˢ–06ᶜˢ, 08ᶜˢ, 09ᶜˢ, 10ᶜˢ, 11ᶜˢ, 12ᶜˢ, 13ᶜˢ, 13bᶜˢ, 14ᶜˢ, 15ᶜˢ, 16ᶜˢ, 16bᶜˢ, 16cᶜˢ, 16dᶜˢ, 16eᶜˢ, 17ᶜˢ, 18ᶜˢ, 19ᶜˢ, 20ᶜˢ) utilisé dans le reste du README.

## Approfondissements (Découverte)

Des compagnons regroupés par palier : chaque palier prolonge un notebook du parcours sans en être une étape obligatoire.

### Autour de 01

*Prérequis : notebook 01 (types de base, patron `Solver`). Une familiarité avec LINQ (C#) aide à goûter le pont, sans être requise.*

| # | Notebook | Ce qu'on y apprend |
|---|----------|---------------------|
| 01b | [Du style déclaratif LINQ au solveur Z3](Z3-01b-Style-Declaratif-Linq-Python.ipynb) · [jumeau Rust](Z3-01b-Style-Declaratif-Linq-Rust.ipynb) | Pont C# Z3.Linq ↔ pyz3 : `assert_and_track`, `unsat_core`, coloration de graphe (Australie) — où le déclaratif surpasse l'impératif |

### Autour de 13

*Prérequis : notebook 13 (`assert_and_track`, `unsat_core`).*

| # | Notebook | Ce qu'on y apprend |
|---|----------|---------------------|
| 13b | [UNSAT cores : le MUS](Z3-13b-UnsatCores-MUS-Python.ipynb) **(BETA)** — jumeau [C#](Z3-13b-UnsatCores-MUS-CSharp.ipynb) · [jumeau Rust](Z3-13b-UnsatCores-MUS-Rust.ipynb) | Compagnon du 13 : core invisible à l'inspection (chaîne de précédences), minimalité non garantie par Z3, MUS (Minimal Unsatisfiable Subset) par algorithme deletion-based, deux preuves du même UNSAT |

### Autour de 16

*Prérequis : notebook 16 (les encodages du meal-planner). Lire 16b d'abord, puis 16c/16d/16e.*

| # | Notebook | Ce qu'on y apprend |
|---|----------|---------------------|
| 16b | [Meal-Planner : données réelles](Z3-16b-Meal-Planner-Data-External-Python.ipynb) — jumeau [C#](Z3-16b-Meal-Planner-Data-External-CSharp.ipynb) **(BETA)** | Couche de données (compagnon du 16) : corpus Ciqual ANSES 2025 × archive RecipeML, lecture en flux (`iterparse`), appariement lexical flou, agrégation pondérée par la masse |
| 16c | [Meal-Planner : capstone patient](Z3-16c-Meal-Planner-Patient-Capstone-Python.ipynb) **(BETA)** — jumeau [C#](Z3-16c-Meal-Planner-Patient-Capstone-CSharp.ipynb) | Capstone (compagnon du 16) : restrictions nutritionnelles (énergie bornée, protéines min, lipides max), menu multi-jours, port du C# `Linq2Z3-08-Meal-Planner-Patient-Capstone-CSharp` |
| 16d | [Meal-Planner : convergence à l'échelle](Z3-16d-Meal-Planner-Convergence-Scale-Python.ipynb) **(BETA)** — jumeau [C#](Z3-16d-Meal-Planner-Convergence-Scale-CSharp.ipynb) | Convergence (compagnon du 16) : l'encodage décide de la tractabilité — index+disjonction explose, `Array` non résolu dans le budget de 15 s (`unknown`), one-hot pseudo-booléen (`PbEq`/`PbLe`/`PbGe`) passe à l'échelle |
| 16e | [Meal-Planner : optimisation](Z3-16e-Meal-Planner-Optimize-Python.ipynb) **(BETA)** — jumeau [C#](Z3-16e-Meal-Planner-Optimize-CSharp.ipynb) | Optimisation (compagnon du 16) : du SAT à l'OPT — `minimize`/`maximize`, `add_soft` (MaxSAT souple), multi-objectif natif (`pareto`/`box`), glouton vs optimum global |

## Ouvrage de référence

**Yurichev, Dennis — *SAT/SMT by Example* (édition publique du 12 février 2023, 666 pages)** — l'ouvrage-ancrage de la série. Compendium pratique de résolution SAT/SMT par l'exemple, centré Z3 et PySMT, organisé en chapitres thématiques (théories, tactiques, optimisation, puzzles, UNSAT cores, bit-vectors, arithmétique réelle, etc.) qui correspondent chapitre par chapitre aux notebooks de cette série. Gisement : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Satisfiability and SMT Solvers\2023 - SAT_SMT_by_example.pdf` (16,45 Mo, magic bytes `%PDF`).

### Index chapitré (série Z3-API ↔ Yurichev)

| Carnet | Section Yurichev | Thème |
|--------|-----------------|-------|
| Z3-01, Z3-01ᶜˢ | Ch. 1 Introduction (p. 11) + Ch. 2 Basics (p. 14) | Solver API, théories de base, modèles |
| Z3-01b | Ch. 9 Graph coloring (p. 317) | `assert_and_track`, coloration de graphe (Australie) |
| Z3-02, Z3-02ᶜˢ | §8.1 Sudoku (p. 205), Ch. 8 Recreational mathematics and puzzles | Sudoku comme CSP, visualisation |
| Z3-03, Z3-03ᶜˢ | Ch. 16 Toy decompiler (p. 469) + Ch. 5 Verification (p. 132) | `Tactic`, `BitVec`, `Array` — l'API de tactiques (`Tactic`, `Then`, `OrElse`) n'apparaît pas dans l'ouvrage, le rattachement est thématique |
| Z3-04, Z3-04ᶜˢ | Ch. 6 Regular expressions (p. 166) | `String`, `Re` (théorie des chaînes) |
| Z3-05, Z3-05ᶜˢ | Ch. 20 First-Order Logic (p. 559) | `ForAll`, `Exists`, réfutation, `unknown` |
| Z3-06, Z3-06ᶜˢ | Ch. 14 MaxSAT/MaxSMT (p. 383) | `Optimize`, MaxSAT, Pareto |
| Z3-08, Z3-08ᶜˢ | Ch. 10 Knapsack problems (p. 332) | `Optimize.minimize`, ordonnancement |
| Z3-09, Z3-09ᶜˢ | §8.2 Zebra puzzle (p. 232), Ch. 8 | Einstein's riddle / Zebra puzzle |
| Z3-10, Z3-10ᶜˢ | §8.10 Alphametics (p. 276), Ch. 8 | Cryptarithmetic SEND + MORE = MONEY |
| Z3-11, Z3-11ᶜˢ | Ch. 9 Graph coloring : §9.1 Map coloring (p. 317) + §9.5 Register allocation using graph coloring (p. 326), §8.4.3 Counting all solutions (p. 254) | Coloration de graphe, nombre chromatique |
| Z3-12, Z3-12ᶜˢ | §2.2.1 School-level system of equations (p. 14) + §2.2.6 Theories (p. 18), §3.6 Art of problem solving (p. 46), §3.11 Integer factorization using Z3 SMT solver (p. 79) | Real arithmetic, irrationnels algébriques — l'objet-racine (`root-obj`) n'apparaît pas dans l'ouvrage |
| Z3-13, Z3-13ᶜˢ | §3.13.2 Unsat core (p. 90), Ch. 3 Equations | UNSAT cores, `assert_and_track` |
| Z3-13b, Z3-13bᶜˢ | §3.13.2 Unsat core (p. 90), Ch. 3 Equations | MUS (Minimal Unsatisfiable Subset) |
| Z3-14, Z3-14ᶜˢ | §5.1 Integer overflow (p. 132), Ch. 5 Verification | Bit-vectors, overflow, `ULT`/`UGE` |
| Z3-15, Z3-15ᶜˢ | Ch. 12 Latin squares (p. 346) + §12.4 Magic/Latin square of Knut Vik design (p. 361), Ch. 8 §8.1 Sudoku (p. 205) | Nested arrays 2D, carré magique |
| Z3-16, Z3-16ᶜˢ | Ch. 10 Knapsack problems : §10.1 Popsicles (p. 332), §10.2 Organize your backups (p. 333), §10.3 Packing virtual machines into servers (p. 338) ; Ch. 14 MaxSAT/MaxSMT (p. 383) | Optimize, plan hebdomadaire — **voisine de thème**, pas une section portée : aucune instance de l'ouvrage n'est rejouée, le rattachement est la même famille de problèmes de sac à dos et d'allocation |
| Z3-16b, Z3-16bᶜˢ | — (exclusion justifiée) | Couche de données (corpus Ciqual, archive RecipeML) sans appel au solveur |
| Z3-16c, Z3-16cᶜˢ | §2.1 One-hot encoding (p. 14), §10.3 Packing virtual machines into servers (p. 338), §14.5 Assignment problem (p. 397), Ch. 11 Social Golfer Problem (p. 343) | Capstone patient, satisfiabilité pure sous restrictions nutritionnelles |
| Z3-16d, Z3-16dᶜˢ | §2.1 One-hot encoding (p. 14), §10.3 Packing virtual machines into servers (p. 338), §14.8 Packing students into a dorm (p. 405), §22.7.3 Kangaroo (p. 626) | Trois encodages d'un même théorème à l'échelle ; `PbEq`/`PbGe`/`PbLe` n'apparaissent pas dans l'ouvrage |
| Z3-16e, Z3-16eᶜˢ | §2.3.4 MaxSAT (p. 31), Ch. 14 MaxSAT/MaxSMT (p. 383) : §14.1 Making smallest possible test suite using Z3 (p. 383), §14.5 Assignment problem (p. 397), §14.8 Packing students into a dorm (p. 405) | `minimize`/`maximize`, `add_soft` ; le mode `priority='box'` n'apparaît pas dans l'ouvrage |
| Z3-17, Z3-17ᶜˢ | §5.2 Formal verification of population count functions using CBMC (p. 138), intertitre « SMT arrays » (p. 148) + §8.1.2 Simple sudoku in SMT using functions and array (p. 212) | Array theory général, `Select`/`Store` |
| Z3-18, Z3-18ᶜˢ | Ch. 12 Latin squares (p. 346), §8.1 Sudoku (p. 205) + §8.1.2 Simple sudoku in SMT using functions and array (p. 212) | Sudoku modes `Array` vs `Constants` |
| Z3-19, Z3-19ᶜˢ | — (exclusion justifiée) | Ordre lexicographique et front de Pareto, comparés à la somme pondérée : comparaison sans équivalent dans l'ouvrage |
| Z3-20, Z3-20ᶜˢ | — (exclusion justifiée) | Machine de Gödel ; le carnet Python cite sa source propre, Schmidhuber (2006), et le jumeau C# y renvoie |
| Z3-21 | — (exclusion justifiée) | Vérification appliquée d'un programme contre un contrat faible ou fort : la notion de contrat de spécification et le contre-exemple de priorité ne sont pas traités par l'ouvrage |

Les **jumeaux Rust** (`Z3-08`, `Z3-09`, `Z3-11`, `Z3-12`, `Z3-13`, `Z3-13b`, `Z3-17`, `Z3-18`, `Z3-19`) suivent la ligne de leur jumeau Python : mêmes sections, même crédit.

Le **crédit explicite** à l'ouvrage est porté par une section `## Source` dans la cellule d'introduction de chaque carnet qui a une contrepartie dans le livre, jumeaux C# et Rust compris (tri nominatif carnet par carnet : #19278). Quatre sujets n'en portent pas, et c'est voulu : `Z3-16b` est une couche de données sans appel au solveur ; `Z3-19` (ordre lexicographique, front de Pareto) n'a pas d'équivalent dans l'ouvrage, où « lexicographic », « Pareto » et « multi-objective » n'apparaissent pas ; `Z3-20` (machine de Gödel) cite sa propre source, Schmidhuber (2006), dans le carnet Python, auquel le jumeau C# renvoie ; `Z3-21` (contrat faible contre priorité) vérifie un programme contre une spécification et n'a pas de contrepartie dans l'ouvrage. Dans la série sœur `Z3-Linq2Z3`, l'index chapitré vit dans son propre README. À noter : « Z3: An Efficient SMT Solver » (de Moura & Bjørner, TACAS 2008) est le **papier de référence** du solveur, déjà référencé dans le dépôt. Le **livre pratique** de Yurichev, distinct du papier, est désormais référencé comme ouvrage-ancrage de la série.

## Présentation

**Z3** (Microsoft Research) est un solveur SMT (*Satisfiability Modulo Theories*) qui résout des systèmes de contraintes sur des entiers, des réels, des booléens, des vecteurs de bits, des tableaux et des chaînes. Cette série utilise **z3-py** (package pip `z3-solver`), le binding Python officiel qui expose **l'intégralité** de l'API Z3 : `Solver`, `Optimize`, théories (BitVec, Array, String, Real), tactiques et quantificateurs.

L'intérêt pédagogique : au lieu d'écrire un algorithme de backtracking pour un Sudoku ou un planificateur, on décrit les contraintes (une seule valeur par case, pas de doublon par ligne) et le solveur trouve les solutions. Ce changement de paradigme — de l'impératif au déclaratif — est au cœur de cette série.

### Python (z3-py) vs C# (Z3.Linq)

Une série sœur existe en C# : [SymbolicAI/Z3-Linq2Z3/](../Z3-Linq2Z3/README.md), basée sur le binding **Z3.Linq** qui traduit des expressions LINQ en formules SMT. La série Python présentée ici va plus loin : z3-py n'impose **aucune couche déclarative restrictive**, ce qui donne accès à l'API complète (tactiques, `Optimize`, théories de bas niveau).

| Aspect | Z3.Linq (C#) | z3-py (Python, cette série) |
|--------|--------------|------------------------------|
| **Binding** | LINQ -> Z3 (déclaratif) | API Z3 directe (impératif-symbolique) |
| **Theories** | Entiers, arrays (via lambdas) | BitVec, Array, String, Real, quantificateurs |
| **Optimisation** | Limitée | `Optimize` complet (maximize/minimize) |
| **Tactiques** | Non exposées | `Tactic`, `Then`, `Repeat` |
| **Courbe** | Syntaxe C# familière | API Python explicite, plus de contrôle |

### Déclaratif vs Impératif

| Aspect | Impératif (classique) | Déclaratif (Z3) |
|--------|----------------------|---------------------|
| **Approche** | Écrire l'algorithme de résolution | Décrire les contraintes, laisser le solveur résoudre |
| **Complexité** | Backtracking, heuristiques, pruning | Syntaxe Python naturelle |
| **Évolution** | Modifier l'algorithme pour chaque nouveau problème | Ajouter des contraintes, le solveur s'adapte |
| **Vérification** | Tester les solutions | Les solutions satisfont les contraintes par construction |
| **Limite** | Difficile à généraliser | Performance sur les très grandes instances |

## Fil pédagogique

1. **Notebook 01** pose les bases : le patron `Solver()`, les types de base (`Int`, `Bool`, `Real`), les réponses `sat`/`unsat`/`unknown`, et l'optimisation avec `Optimize`
2. **Notebook 02** applique l'approche déclarative au Sudoku : modélisation par `Distinct`, résolution et visualisation (donné en noir / résolu en bleu)
3. **Notebook 03** explore les tactiques (`simplify`, `Then`, `OrElse`), les théories `BitVec` (arithmétique modulaire) et `Array` (tableaux symboliques)
4. **Notebook 04** introduit la théorie des chaînes : `String`, `Contains`, `IndexOf`, `Replace`, et les expressions régulières (`Re`, `Star`, `Range`, `InRe`)
5. **Notebook 05** aborde les quantificateurs (`ForAll`, `Exists`) et la notion de preuve formelle par réfutation (une formule est valide si sa négation est insatisfiable), avec le cas honnête `unknown`
6. **Notebook 06** explore l'optimisation avancée : contraintes hiérarchiques pondérées, objectifs multiples, front de Pareto et MaxSAT (contraintes souples)
7. **Notebook 01b** fait le pont avec la série sœur C# Z3.Linq : il montre que l'idiome déclaratif LINQ (`where`/`select`) et l'API impérative pyz3 (`s.add`) expriment la même intention, puis exploite le noyau d'insatisfiabilité (`unsat_core`) et la coloration de graphe (carte d'Australie) pour révéler où le déclaratif surpasse l'impératif
8. **Notebook 08** applique l'optimisation à l'ordonnancement de tâches (job-shop scheduling, NP-difficile) : la contrainte disjonctive `Or(s_a + d_a ≤ s_b, s_b + d_b ≤ s_a)` (exclusion mutuelle sur une machine) et l'objectif de makespan minimal (`Optimize.minimize`) révèlent où le solveur surpasse une heuristique gloutonne FIFO — l'optimum trouvé (8 h) écrase le glouton (14 h)

9. **Notebook 09** illustre la **satisfiabilité** pure (versus l'optimisation du 08) sur l'énigme d'Einstein : l'encodage par position (25 variables entières) transforme un puzzle qualitatif en contraintes arithmétiques (`Distinct`, égalités, adjacences), et `Solver` trouve l'unique solution en quelques millisecondes là où la brute force affronte (5!)^5 = 24,9 milliards de combinaisons — l'unicité est **prouvée** par négation (`unsat`)
10. **Notebook 10** généralise à l'**arithmétique symbolique sur entiers** avec les cryptarithmes (`SEND + MORE = MONEY`) : chaque lettre est un `Int` dans `{0..9}`, `Distinct` impose l'unicité, et l'équation positionnelle (`1000·S + 100·E + …`) est résolue par propagation — Z3 trouve l'unique solution (`9567 + 1085 = 10652`) en millisecondes tandis que la brute force affronterait `P(10,8) = 1 814 400` candidats (jamais énumérés dans le carnet), illustrant le gain du paradigme déclaratif
11. **Notebook 11** aborde la **coloration de graphe** (NP-complet) sur le graphe de Petersen : une variable `Int` par sommet, des contraintes d'arêtes `C_a != C_b`, et une **recherche linéaire sur k** qui trouve le nombre chromatique `chi = 3` **et le prouve minimal** (`k = 2` → `unsat`). Là où le glouton first-fit hésite (3 ou 4 couleurs selon l'ordre) sans jamais certifier l'optimum, le verdict `unsat` de Z3 est une **preuve formelle** d'impossibilité — la double capacité (trouver ET prouver) est le cœur de l'apport SMT en optimisation combinatoire

12. **Notebook 12** passe aux **réels** via la théorie `Real` : trois capacités inaccessibles au calcul numérique flottant — solution rationnelle **exacte** (`x + y = 1`, `x − y = 3` → `x = 2`, `y = −1`, sans aucun arrondi), **irrationnel algébrique** exact (√2 renvoyé comme racine d'un polynôme, affichée `1.4142135623?` — la racine algébrique, pas le flottant tronqué `1.4142…`), et **preuve d'absence sur R** (`x² + 1 = 0` → `unsat`, établi sur le corps des réels tout entier, impossible par échantillonnage numérique). Le saut qualitatif : raisonner sur l'algèbre exacte plutôt que calculer des approximations
13. **Notebook 13** complète la triade `sat`/`unsat`/`unknown` par la **quatrième posture — expliquer** : `unsat` dit *qu'il n'y a pas* de solution, `unsat_core()` dit *pourquoi* (lesquelles contraintes conflictuent). Via `assert_and_track(formule, etiquette)`, Z3 renvoie le sous-ensemble **minimal** de contraintes responsables du conflit — sur une spécification à 5 contraintes, il isole les 2 coupables (`h = 12` vs `h ≠ 12`) en écartant les bornes compatibles et la redondance. L'ingénieur ne debug plus à l'aveugle un système insatisfiable : le solveur pointe chirurgicalement la contrainte à relâcher

14. **Notebook 14** passe à l'**arithmétique machine bornée** via la théorie `BitVec` (entiers modulo 2^n) — le domaine canonique de la vérification formelle de code. Là où `Int` (non borné) rend le débordement inexpressible, `BitVec` le rend **décidable** : preuve qu'il est **inévitable** (`x, y ≥ 2³¹` ⇒ `x + y` déborde, `unsat` par réfutation), preuve de **sécurité** (`p, q < 1000` ⇒ jamais de débordement), et raisonnement **bit-à-bit** (extraction de champ `Extract`, témoin produit par le solveur). Le contraste BV4-vs-Int (`a + b < a` possible sur 4 bits, impossible sur entiers) montre que la largeur fixe *est* la sémantique du débordement
15. **Notebook 15** étend la modélisation du **scalaire à la grille 2D** : un carré latin, un Sudoku 4×4 et un carré magique s'écrivent comme des listes de listes de `Int` contraintes par `Distinct` (lignes/colonnes/blocs) et `Sum` (constante magique 15). 

Le notebook confronte l'encodage déclaratif (idiomatique z3-py) à l'encodage brut de la théorie des tableaux (`Array` de `Array`, `Store`/`Select` imbriqués) — rendant visible ce que le binding C# Z3.Linq masque derrière son DSL `Theorem<Grid>`
16. **Notebook 16** applique la programmation par contraintes à l'**optimisation réaliste d'un meal-planner** : trois encodages d'un même problème (index, énumération, booléen) montrent que l'approche booléenne (`If(sel_i, val_i, 0)`) rend native la relation sélection-caractéristique. `Optimize.minimize` trouve le menu équilibré de coût minimal en un appel, puis une **matrice booléenne `jours × plats`** produit un plan hebdomadaire (fenêtre kcal/jour + variété globale) que ne sait pas énumérer une heuristique gloutonne — la combinatoire fenêtre × variété n'est pas compositionnelle. C'est le terrain où le solveur démontre sa valeur face à un algorithme impératif naïf. **Quatre compagnons (statut BETA)** prolongent ce module sur un corpus réel (Ciqual ANSES 2025 × RecipeML) : **16b** construit la couche de données (lecture en flux, appariement lexical flou), **16c** applique le capstone à un patient avec restrictions nutritionnelles, **16d** confronte les encodages à la tractabilité à l'échelle (le one-hot pseudo-booléen `PbEq`/`PbLe` l'emporte là où l'index+disjonction explose et la théorie des tableaux reste `unknown`), et **16e** passe du SAT à l'optimisation (`Optimize`, `add_soft` MaxSAT, multi-objectif Pareto/box).

17. **Notebook 17** formalise la **théorie des tableaux** de Z3 : un `Array(I, E)` n'est pas une structure mutable mais une **fonction totale** `Index → Élément`, manipulée via `Select` (lire) et `Store` (renvoyer un nouveau tableau modifié en un indice). Le notebook énonce et **vérifie les axiomes de McCarthy** (read-over-write : `Select(Store(A, i, v), i) = v` et `Select(Store(A, i, v), j) = Select(A, j)` pour `i ≠ j`) comme des théorèmes plutôt que des postulats, puis résout des contraintes sur les **contenus** d'un tableau (tableau trié, égalité de deux tableaux) — là où le notebook 15 n'effleurait la théorie qu'en encodage brut (`Array` de `Array`), le 17 la pose comme objet d'étude à part entière.
18. **Notebook 18** confronte **deux modes d'encodage** d'un même Sudoku 4×4 : un par `Int` constants (une variable scalaire par cellule, `c_0_0` … `c_3_3`), l'autre par `Array(Int, Int)` indexé par position. Les contraintes canoniques (domaine `{1..4}`, rangées / colonnes / blocs 2×2 à valeurs distinctes) s'expriment identiquement dans les deux modes, mais la **comparaison** révèle leurs compromis respectifs — granularité et lisibilité des scalaires d'un côté, uniformité fonctionnelle et extensibilité du tableau de l'autre. Cas d'école du **choix d'encodage** en SMT, ce notebook boucle la série sur la modélisation déclarative entamée au notebook 02 (le Sudoku comme premier CSP).
20. **Notebook 20** fait de Z3 le **chercheur de preuves d'une machine de Gödel** (Schmidhuber 2006) : la machine ne remplace sa politique que si elle prouve, pour tout environnement admissible, que la réécriture rapporte plus que « continuer », sa propre recherche future comprise. La preuve passe par réfutation sous des axiomes d'environnement ; un `sat` fournit le contre-exemple qui justifie un refus. Le notebook mesure l'optimalité globale face à une machine gloutonne, le gain abandonné quand une amélioration réelle n'est pas prouvable, et le budget de preuve (`rlimit`) au-delà duquel prouver coûte plus que cela ne rapporte. Il prolonge les preuves par réfutation du notebook 05.
21. **Notebook 21** déplace Z3 vers la **vérification appliquée d'un programme** : répartir un budget entier entre des demandes plafonnées avec priorité explicite. Deux contrats sont écrits dans le domaine fini : le contrat **faible** (conservation de la somme, plafonds respectés) et le contrat **fort** (en plus, le service dans l'ordre de priorité tant que le budget le permet). Une solution qui ne distribue rien peut satisfaire le seul contrat faible. Le notebook cherche avec Z3 une solution du contrat fort compatible avec le faible, rejoue le témoin sur le code, confronte l'encodage à une énumération exhaustive indépendante, injecte une divergence d'encodage pour la voir détectée, puis répare et distingue `sat`, `unsat` dans le domaine déclaré et `unknown` (`rlimit`). Les trois fautes — erreur de spécification, erreur de programme, limite du modèle — sont rapportées séparément.

### Parité de la machine de Gödel

Le carnet [machine de Gödel en C#](Z3-20-Machine-de-Goedel-CSharp.ipynb) reprend les expériences du [carnet Python](Z3-20-Machine-de-Goedel-Python.ipynb) avec le binding natif Microsoft.Z3, les mêmes budgets et quatre figures SVG. Les générateurs aléatoires des deux langages peuvent produire des échantillons et statistiques différents.


## Concepts clés


La série manipule un vocabulaire précis hérité de la programmation par contraintes et de la logique. Le tableau ci-dessous reprend les notions effectivement utilisées dans les notebooks, avec un pointeur vers celui qui les introduit.

| Concept | Description | Notebook |
|---------|-------------|----------|
| **Solveur SMT (Z3)** | Décide la satisfiabilité d'une formule sur des *théories* (entiers, réels, booléens, vecteurs de bits, tableaux, chaînes), pas seulement sur des booléens. | 01 |
| **`Solver` vs `Optimize`** | `Solver` répond sat/unsat (le problème a-t-il une solution ?) ; `Optimize` ajoute un objectif à maximiser ou minimiser sous contraintes. | 01, 06, 16 |
| **`sat` / `unsat` / `unknown`** | Les trois verdicts de `check()` : il existe un modèle / aucune solution / le solveur ne tranche pas (théorie non décidable, timeout). | 01 |
| **Modèle** | L'assignation concrète des variables qui satisfait les contraintes, obtenu via `s.model()`. Un seul exemple parmi les solutions possibles, à n'appeler que sur `sat`. | 01 |
| **Noyau d'insatisfiabilité** | Sous-ensemble minimal de contraintes responsable d'un `unsat` (`unsat_core()`), qui pointe exactement ce qu'il faut assouplir pour rendre le problème réalisable. | 01 |
| **Assertion / contrainte** | Une formule ajoutée au solveur via `s.add(...)`. Dite *dure* (hard) par défaut : elle doit être satisfaite. | 01 |
| **`Distinct`** | Contrainte « tous différents » sur un ensemble de variables, raccourci central pour modéliser un Sudoku, un N-reines ou tout CSP d'exclusivité sans énumérer les inégalités deux à deux. | 02 |
| **`BitVec`** | Vecteur de bits pour l'arithmétique modulaire (modéliser un overflow, un registre, une primitive cryptographique). | 03 |
| **`Array`** | Tableau symbolique fonctionnel (théorie des tableaux : select/store) manipulé comme une valeur, pas comme un effet de bord. | 03, 15, 17, 18 |
| **Tactique** | Transformation du problème avant résolution (`simplify`, `Then`, `OrElse`) pour guider le solveur vers une réponse plus rapide. | 03 |
| **Contrainte dure vs souple** | Dure : doit être satisfaite. Souple (*soft*) : une violation est tolérée moyennant une pénalité, quand on ne peut pas tout satisfaire. | 06 |
| **Exactement-un booléen** | Encodage « exactement un choisi » par variables `Bool` : `Or(...)` (au-moins-un) + exclusion pairwise `Implies(x_i, Not(x_j))` (au-plus-un). Couplé à `If(sel_i, val_i, 0)` pour les sommes conditionnelles (caractéristiques activées par la sélection). | 16 |
| **MaxSAT** | Relaxation des contraintes dures en contraintes souples via des variables booléennes, pour satisfaire un maximum de contraintes simultanément. | 06 |
| **Optimisation lexicographique** | Plusieurs objectifs résolus par priorité de déclaration : le premier objectif est optimisé, puis le second sous la contrainte que le premier reste optimal. | 06 |
| **Front de Pareto** | Ensemble des solutions non-dominées lorsque plusieurs objectifs se contredisent : les compromis optimaux, à départager par un humain. | 06 |
| **Preuve par réfutation** | Une formule est valide si sa négation est insatisfiable (`unsat` sur la négation = la formule tient dans tous les cas). | 05 |

```mermaid
flowchart TD
    A["Assertions / contraintes<br/>s.add(...)"] --> CK["s.check()"]
    CK --> SAT["<b>sat</b>"]
    CK --> UNS["<b>unsat</b>"]
    CK --> UNK["<b>unknown</b>"]
    SAT --> MS["Extraire le modèle<br/>s.model() — un témoin concret"]
    UNS --> UC["Diagnostiquer le noyau<br/>unsat_core() — quelles contraintes<br/>conflictuent ?"]
    UNK --> LIM["Reconnaître la limite<br/>théorie non décidable /<br/>quantificateurs / timeout"]
```

Les **trois verdicts** de `check()` appellent trois postures distinctes — c'est l'épine dorsale de l'usage du solveur, posée au notebook 01 et raffinée jusqu'au noyau d'insatisfiabilité et à la preuve par réfutation.

## Installation

| Besoin | Détail |
|--------|--------|
| **Python 3.10+** | [Download](https://www.python.org/downloads/) |
| **z3-solver** | `pip install z3-solver` |
| **matplotlib** | `pip install matplotlib` (visualisation, notebooks 02 et 08) |
| **Kernel Jupyter** | `python3` |

> Les notebooks sont autonomes : les imports sont inclus dans la cellule de setup de chaque notebook. Le package s'appelle `z3-solver` (et non `z3`).

```bash
# Installation complete
pip install -r requirements.txt
```

## Objectifs d'apprentissage

À l'issue de cette série, l'étudiant sera capable de :

1. **Modéliser** un problème de satisfaction de contraintes en Python avec z3-py
2. **Utiliser** les types et théories Z3 (`Int`, `Real`, `Bool`, `BitVec`, `Array`, `String`)
3. **Optimiser** une fonction objectif sous contraintes (`Optimize`)
4. **Comparer** l'approche déclarative (Z3) aux approches impératives (backtracking, CP)
5. **Appliquer** la résolution SMT à des problèmes concrets (Sudoku, ordonnancement, allocation)

## Domaines d'application

Le pattern « décrire les contraintes, laisser le solveur résoudre » s'applique dès qu'un problème se réduit à un système de contraintes sur des variables. Les exercices de la série en couvrent plusieurs, et l'usage industriel de Z3 en couvre d'autres :

- **Résolution de puzzles et CSP** : Sudoku, N-reines, cryptarithmes, carrés latins et magiques — modélisation déclarative (`Distinct`, `And`, `Or`, `Sum`), sans écrire de backtracking à la main. Le notebook 02 en fait l'expérience sur le Sudoku, le notebook 15 sur les grilles 2D (carré latin, carré magique). Comparer avec les 10 autres approches algorithmiques de la [série Sudoku](../../../Sudoku/README.md).
- **Ordonnancement (scheduling)** : placer des tâches dans le temps sous contraintes de précédence, de ressources et de fenêtres (notebook 08, job-shop ; exercice 2 du notebook 01). Le solveur trouve un planning réalisable, ou retourne le noyau d'insatisfiabilité qui pointe les contraintes conflictuelles.
- **Allocation de ressources** : maximiser un gain ou minimiser un coût sous bornes et exclusivités (notebook 01, exercice 3 ; notebook 06 ; notebook 16, meal-planner à coût minimal). `Optimize` traitera directement la fonction objectif.
- **Vérification de programmes** : prouver qu'un code respecte sa spécification (absence d'overflow entiers via `BitVec`, invariants de boucle, propriétés de sûreté) — l'usage industriel historique de Z3 en analyse statique et model-checking.
- **Configuration** : sélectionner des options compatibles (catalogue produit, planning d'emplois du temps) parmi un ensemble de contraintes d'exclusion et de cardinalité. MaxSAT (notebook 06) permet de relâcher les préférences les moins importantes quand tout n'est pas satisfaisable.
- **Cryptanalyse et sécurité** : raisonner sur des schémas via `BitVec` (trouver des collisions, des contre-exemples à une propriété cryptographique, des attaques symboliques sur des protocoles).

## Contexte technique

**z3-py** combine deux technologies :

- **Z3** : solveur SMT (*Satisfiability Modulo Theories*) capable de résoudre des contraintes sur des entiers, réels, booléens, vecteurs de bits, tableaux et chaînes
- **Python** : le binding `z3-solver` expose l'API C++ de Z3 via des wrappers Python, avec surcharge des opérateurs (`==`, `+`, `*`) pour construire des formules symboliques de façon naturelle

### Liens

- [Z3 Guide (officiel)](https://microsoft.github.io/z3guide/) — documentation et tutoriels
- [Z3 Python API](https://z3prover.github.io/api/html/namespacez3py.html) — référence de l'API z3-py
- [PyPI : z3-solver](https://pypi.org/project/z3-solver/) — package pip
- [Série Z3 C# (Z3.Linq)](../Z3-Linq2Z3/README.md) — série sœur en .NET 9
- [Série Sudoku](../../../Sudoku/README.md) — compare Z3 à 10 autres approches algorithmiques

## Références académiques

La série manipule un vocabulaire précis (SMT, tactiques, MaxSAT, théories) hérité de la logique et de la vérification automatique. Les fondements théoriques et les papiers fondateurs des concepts introduits :

| Référence | Couverture |
|-----------|------------|
| de Moura & Bjorner, "Z3: An Efficient SMT Solver" (TACAS 2008) | Solveur Z3 utilisé tout au long de la série |
| Nieuwenhuis, Oliveras & Tinelli, "Solving SAT and SAT Modulo Theories: From an Abstract DPLL Procedure to DPLL(T)" (JACM 2006) | Fondements théoriques de la résolution SMT (DPLL(T)) |
| de Moura & Passmore, "The Strategy Challenge in SMT Solving" (2013) | Tactiques et stratégies de résolution (notebook 03) |
| Morgado, Heras, Liffiton, Planes & Marques-Silva, "Iterative and core-guided MaxSAT solving: A survey and assessment" (Constraints 2013) | MaxSAT, relaxation des contraintes dures en souples (notebook 06) |

## Ouvrages-ancrage

Issue de référence : #19278. L'ouvrage-ancrage de la série est le Yurichev décrit en tête de fichier (section « Ouvrage de référence », avec l'index chapitré série ↔ livre) — la présente section y renvoie et n'en duplique pas l'entrée. La copie archivée (`G:\Mon Drive\MyIA\IA\Bibliographie IA\Symbolic\Satisfiability and SMT Solvers\2023 - SAT_SMT_by_example.pdf`) a été lue le 27/10/2026 sur ses 666 pages : les folios de l'index ci-dessus sont ancrés firsthand sur cette lecture. Les lignes encore « à confirmer » — index `Z3-15`/`Z3-16` et mapping des carnets `Z3-Linq2Z3` — ont été confirmées par une nouvelle lecture de la **même copie** (PyMuPDF 1.27.2.3) : folio = index PDF − 1, numéro de section relevé sur la page elle-même, jamais dans le sommaire imprimé (les deux pagination divergent). Pour `Z3-16`, la lecture est confirmée mais le lien est de **voisinage de thème** et non de section portée — voir « Portée du mapping ».

### Mapping carnet ↔ livre (mapping de l'issue #19278 pour les carnets Z3-Linq2Z3 ; confirmé par lecture effective du PDF)

Confirmation de la **tranche R2 de #19278** : lecture effective, carnet par carnet, des chapitres Yurichev correspondants contre les carnets `Z3-Linq2Z3`. La colonne « Vérification » porte la section et le folio relevés sur la page de l'ouvrage archivé.

| Thème du livre | Notebook porteur | Section Yurichev (folio imprimé) | Vérification |
|----------------|------------------|-----------------------------|--------------|
| Solver API, theories, modèles | série Z3-API entière | Ch. 1 Introduction (p. 11), Ch. 2 Basics (p. 14) | OK (la série entière relève du livre ; pas d'inventaire chapitre-par-chapitre) |
| Array theory, Nested arrays | `Z3-Linq2Z3/Linq2Z3-04-Array-Theory-CSharp`, `Linq2Z3-05-Nested-Arrays-2D-CSharp` | Ch. 8 §8.1 Sudoku (p. 205) + §8.1.2 Simple sudoku in SMT using functions and array (p. 212), Ch. 12 Latin squares (p. 346) + §12.4 Magic/Latin square of Knut Vik design (p. 361) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| Cryptarithmetic | `Z3-Linq2Z3/Linq2Z3-13-Cryptarithmetic-SMT-CSharp` | Ch. 8 §8.10 Alphametics (p. 276) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| MaxSAT / Optimize | `Z3-Linq2Z3/Linq2Z3-14-Optimize-MaxSAT-CSharp` | Ch. 14 MaxSAT/MaxSMT (p. 383), Ch. 10 Knapsack problems (p. 332) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| Bit-vectors, overflow | `Z3-Linq2Z3/Linq2Z3-15-BitVectors-Overflow-CSharp` | Ch. 5 §5.1 Integer overflow (p. 132) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| UNSAT cores | `Z3-Linq2Z3/Linq2Z3-17-Unsat-Cores-CSharp` | Ch. 3 §3.13.2 Unsat core (p. 90) + §3.13.3 Stress test (p. 92) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| Einstein's riddle & puzzles | `Z3-Linq2Z3/Linq2Z3-18-Einsteins-Riddle-CSharp`, `Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp` | Ch. 8 §8.2 Zebra puzzle (p. 232) + §8.1 Sudoku (p. 205) | OK (section et folio relevés sur la page de l'ouvrage archivé) |
| Real arithmetic | `Z3-Linq2Z3/Linq2Z3-16-Real-Arithmetic-CSharp` | Ch. 2 §2.2.1 School-level system of equations (p. 14) + §2.2.6 Theories (p. 18) | Corrigé (#19278) : le ch. 4 « Proofs » (p. 106), cité jusque-là, ne contient aucune occurrence de `Real` ; section et folio relevés sur la page de l'ouvrage archivé |
| Expression rewriting (extension du DSL) | `Z3-Linq2Z3/Linq2Z3-20-Theorem-Rewriters-CSharp` | Ch. 4 §4.5 Simplifying long and messy expressions using Z3 (p. 113) | OK (section et folio relevés sur la page de l'ouvrage archivé) |

**Portée du mapping.** Il relie chaque carnet à la section de l'ouvrage qui traite le même sujet — il n'affirme pas que le carnet reprend l'**instance** de l'ouvrage. Le lien ainsi établi se distingue par sa **nature** : la section **portée** par le carnet, que le carnet met en œuvre, ou la section **voisine de thème**, que le carnet ne met pas en œuvre mais dont il traite le sujet — c'est le cas de `Z3-16` : le carnet ne rejoue aucune instance des chapitres 10 et 14 qu'il cite, et son plan de repas se range dans la même famille de problèmes de sac à dos et d'allocation. Sur les trois carnets dont l'instance a été confrontée ligne à ligne : `Linq2Z3-13-Cryptarithmetic-SMT-CSharp` reprend bien l'alphamétique du livre (§8.10, p. 276 — `SEND + MORE = MONEY`, mêmes lettres et même équation) ; `Linq2Z3-02-Sudoku-Theorem-vs-Array-CSharp` et `Linq2Z3-18-Einsteins-Riddle-CSharp` en reprennent le **cadre d'encodage** (§8.1.2, p. 212 ; §8.2, p. 232), mais résolvent des instances qui leur sont propres — la grille du livre (§8.1, p. 205) est le « world's hardest sudoku » à 23 indices, et le puzzle du livre a pour réponse que le Japonais possède le zèbre.

## FAQ / Troubleshooting

| Problème | Solution |
|----------|----------|
| **`ModuleNotFoundError: No module named 'z3'`** | Le package pip s'appelle `z3-solver` (et non `z3`). Installer avec `pip install z3-solver`, puis `import z3`. Le notebook 0 le rappelle dans sa cellule de setup. |
| **Twins C# sous Linux ou macOS Apple Silicon : `libz3` introuvable** | Le package NuGet `Microsoft.Z3` ne livre la bibliothèque native que pour Windows x64 et macOS Intel. La première cellule des twins C# charge alors celle du paquet Python `z3-solver` par [`Z3NativeLoader.cs`](Z3NativeLoader.cs) : installer `z3-solver` dans l'environnement où `python3` le trouve, ou définir `Z3_LIBRARY_PATH` vers le dossier qui contient `libz3.so` (`libz3.dylib` sous macOS). `pip install z3-solver==4.12.2.0`, la version du package NuGet, redonne exactement les sorties committées. |
| **`check()` renvoie `unknown`** | Le solveur ne peut pas conclure : théorie non décidable, quantificateurs (notebook 5) ou timeout. Simplifier le modèle, changer de tactique (`Then`, `OrElse`, notebook 3) ou augmenter le timeout du solveur. |
| **`s.model()` échoue ou lève une exception** | `model()` n'a de sens que si `check() == sat`. Sur `unsat`, il n'y a pas de modèle à extraire (consulter `unsat_core()` à la place) ; sur `unknown`, le résultat est incertain. |
| **`Optimize` ou `Solver` ?** | `Solver` = satisfiabilité seule (le problème a-t-il une solution ?). Dès qu'il y a un objectif à maximiser/minimiser, utiliser `Optimize` (notebook 1 §4, notebook 6). |
| **Plusieurs objectifs — ordre des résultats** | Z3 résout les objectifs de manière *lexicographique* (ordre de déclaration). Déclarer en priorité l'objectif le plus important : il sera optimisé, puis le suivant sous la contrainte que le premier reste optimal (notebook 6). |
| **Lenteur sur une grande instance** | Z3 est NP-difficile : la performance n'est pas garantie. Factoriser les contraintes communes, borner le domaine des entiers, appliquer une tactique, ou décomposer le problème en sous-problèmes. |

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Cette série vous a donné accès à **l'intégralité de la machinerie Z3**, sans la couche déclarative restrictive d'un binding de haut niveau. L'arc pédagogique suit une montée en abstraction délibérée :

- **Le geste fondateur** — modéliser un problème non pas comme un algorithme (backtracking, heuristiques) mais comme un *ensemble de contraintes* que le solveur satisfait automatiquement. Le patron `Solver()` de z3-py incarne ce basculement : déclarer des variables symboliques (`Int`, `Bool`, `Real`), ajouter des assertions, lire le verdict `sat`/`unsat`/`unknown`. C'est le socle posé au notebook 01 (types de base, optimisation avec `Optimize`) sur lequel tout le reste se construit.
- **La pleine puissance de l'API, délibérément exposée** — là où la série sœur Z3.Linq (C#) masque l'API derrière LINQ, z3-py ouvre **toutes** les théories et tous les leviers : les **tactiques** (`simplify`, `Then`, `OrElse`) pour transformer le problème avant résolution (notebook 03), les **vecteurs de bits** `BitVec` pour l'arithmétique modulaire et la cryptanalyse, les **tableaux symboliques** `Array` (théorie `select`/`store`), les **chaînes et regex** `String`/`Re` (notebook 04, où Z3 *génère* un témoin satisfaisant un motif, pas seulement le vérifie), et les **quantificateurs** `ForAll`/`Exists` avec la preuve par réfutation (notebook 05).

- **L'instrument** — les outils qui opérationnalisent chaque facette du solveur : `Distinct` pour l'exclusivité (Sudoku, N-reines), le **noyau d'insatisfiabilité** `unsat_core()` qui pointe exactement les contraintes conflictuelles, et l'**optimisation avancée** du notebook 06 — contraintes hiérarchiques pondérées, objectifs multiples lexicographiques, **front de Pareto** pour les objectifs contradictoires, et **MaxSAT** pour relâcher les contraintes les moins importantes quand tout n'est pas satisfaisable. Chaque notebook dévoile un levier de plus que les approches impératives n'offrent pas.
- **La finesse** — que la distinction **satisfiabilité vs optimisation** structure l'usage du solveur : `Solver` répond « le problème a-t-il une solution ? » (`sat`/`unsat`), `Optimize` ajoute « quelle est la *meilleure* solution ? ». Et que les trois verdicts (`sat`/`unsat`/`unknown`) appellent trois postures distinctes : extraire un modèle, diagnostiquer le noyau d'insatisfiabilité, ou reconnaître honnêtement la limite du solveur (théorie non décidable, quantificateurs, timeout).

La thèse est puissante et honnêtement présentée : z3-py ne promet pas la performance (Z3 est NP-difficile), mais il promet l'**expressivité** — modéliser ce que l'on *veut*, dans un langage naturel riche (entiers, réels, bits, tableaux, chaînes, quantificateurs), et laisser le solveur faire le travail de recherche. Le compromis est clair : on troque la garantie de performance contre la concision déclarative et l'accès aux théories.

```mermaid
flowchart TD
    Q{"Un objectif<br/>à optimiser ?"}
    Q -->|"non — juste décider"| SOLV["<b>Solver</b><br/>sat / unsat"]
    Q -->|"oui"| OPT["<b>Optimize</b><br/>maximize / minimize"]
    OPT --> MO{"Plusieurs<br/>objectifs ?"}
    MO -->|"un seul"| ONE["Solution optimale<br/>unique"]
    MO -->|"par priorité"| LEX["Lexicographique<br/>optimise puis gèle<br/>l'optimum précédent"]
    MO -->|"contradictoires"| PARETO["Front de Pareto<br/>compromis non-dominés"]
    PARETO --> MAXSAT["MaxSAT<br/>relâche en souples pondérées<br/>les contraintes les moins critiques"]
```

Le diagramme ci-dessus situe les deux postures du solveur — **décider** (`Solver`) ou **optimiser** (`Optimize`) — et l'escalade du notebook 06 : d'un objectif unique à plusieurs objectifs par priorité (lexicographique), puis, lorsque les objectifs se contredisent, au **front de Pareto** et à la relaxation **MaxSAT**.

### Prochaines étapes

- **Série sœur Z3 C# (Z3.Linq)** : [Z3-Linq2Z3](../Z3-Linq2Z3/README.md) propose la même idée — décrire des contraintes, laisser le solveur résoudre — mais via le binding LINQ en .NET 9. C'est le miroir de cette série pour les développeurs C# : plus restrictif (pas de tactiques ni de `BitVec` exposés directement) mais plus idiomatique en C#. Comparer les deux fait saisir le compromis entre abstraction déclarative et contrôle de bas niveau.
- **Comparaison multi-paradigmes** : la [série Sudoku](../../../Sudoku/README.md) compare Z3 à **10 autres approches algorithmiques** (backtracking, DLX, CP-SAT, métaheuristiques, inférence probabiliste, réseaux de neurones) sur un même problème NP-complet — le terrain idéal pour situer Z3 dans le spectre des solveurs.
- **Regex symbolique à l'échelle** : la théorie des chaînes du notebook 04 (`Re`/`InRe`, génération de témoin) trouve son aboutissement dans [Sudoku-13 — Automates symboliques](../../../Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb) (Epic **#2978**), qui met en scène la distinction reconnaissance (RE#, temps linéaire) vs résolution (Z3, production de témoin) sur une grille de Sudoku.
- **Programmation par contraintes industrielle** : la série [Search](../../../Search/README.md) (Part 2-CSP, OR-Tools CP-SAT) généralise la modélisation par contraintes à une famille plus large de problèmes d'optimisation, avec un solveur (CP-SAT) dont le compromis performance/expressivité diffère de Z3.
- Pour la pratique : reprenez le [notebook 06 (Advanced Optimization)](Z3-06-Advanced-Optimization-Python.ipynb) et formulez un problème multi-objectifs de votre choix (allocation budgétaire, planning sous préférences contradictoires). 

Explorez ensuite la frontière de Pareto : quelles solutions le solveur propose-t-il, et comment MaxSAT permet-il de relâcher les contraintes les moins critiques quand le problème devient irréalisable ? C'est l'exercice le plus formateur pour saisir la différence entre *satisfaire* et *optimiser*.

### Le fil rouge

La programmation par contraintes avec z3-py propose un changement de regard sur la résolution de problèmes : ne plus demander « quel algorithme écrire pour résoudre ceci ? » mais **« quelles contraintes doivent être satisfaites, et quelle est la meilleure solution parmi celles qui le sont ? »**. Cette série vous a donné l'API complète (types, théories, tactiques, quantificateurs), les deux postures (`Solver` pour décider, `Optimize` pour optimiser), et l'intuition des compromis (expressivité vs performance, contraintes dures vs souples, Pareto quand les objectifs se contredisent) — en gardant à l'esprit que Z3 n'est qu'un point du spectre des solveurs, et que la compétence est de savoir quand l'utiliser plutôt qu'un backtracking, un CP-SAT ou une métaheuristique.

### Parité du compagnon 13b

Le carnet [UNSAT cores et MUS en C#](Z3-13b-UnsatCores-MUS-CSharp.ipynb) reprend les deux modèles du [carnet Python](Z3-13b-UnsatCores-MUS-Python.ipynb) avec l'API native Microsoft.Z3 et vérifie l'irréductibilité par suppression. Les exercices dans les deux versions fournissent des modèles à compléter par des étiquettes et vérifient les réponses.
