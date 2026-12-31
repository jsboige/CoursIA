# Carte de l'écosystème Rust — correspondance bibliothèques → crates, série par série

> REFERENCE — vivante — dernière révision 2026-12-29
>
> **Provenance** : [Epic #26510](https://github.com/jsboige/CoursIA/issues/26510) (Parité Rust), **Pli 1** [#26513](https://github.com/jsboige/CoursIA/issues/26513). Ce document est la table de correspondance que le pli 1 doit livrer. Il rend possibles le choix des carnets (pli 2) et le gabarit de portage (pli 3).
>
> **Pli 2 bis** — le grand tapis des portages Rust, une table par page, claims compris ([#32251](https://github.com/jsboige/CoursIA/issues/32251)) : [rust-ports/README.md](rust-ports/README.md).

## Ce que ce document établit

Une fois les bibliothèques cibles choisies et les écueils de traduction connus, porter un carnet coûte nettement moins que l'écrire la première fois (leçon des marathons de parité Python/C# #4956, #26070). Rust s'ajoute à ce geste. Cette table met en regard, **série par série** :

- les bibliothèques Python et C# que les carnets **utilisent vraiment** (mesurées dans les carnets, jamais supposées) ;
- le crate Rust cible ;
- le verdict : **natif** / **pont** (pyo3, j4rs, autre) / **implémentation brute** / **hors périmètre** ;
- la qualification de licence et les écueils de traduction.

## Méthode — partir du dépôt, pas de l'écosystème

On cherche d'abord quelles bibliothèques les carnets utilisent **vraiment** (imports Python, `#r "nuget:"` C#), puis leur équivalent Rust. Un comptage par série se fait **par commande, citée ici** :

```bash
python scripts/notebook_tools/rust_ecosystem_census.py            # tout le corpus
python scripts/notebook_tools/rust_ecosystem_census.py --series <Série>
python scripts/notebook_tools/rust_ecosystem_census.py --json     # sortie machine
```

L'organe [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) :

- prend le corpus des carnets **suivis par git** sous `MyIA.AI.Notebooks/`, hors sorties `_output` et jumeaux de traduction `_en` (la même sélection que l'inventaire de l'Epic, comptée en chemins bruts : 1 770 carnets) ;
- extrait, par cellule de code, les modules Python de niveau supérieur importés (`import X`, `from X import …`) et les paquets NuGet chargés (`#r "nuget: Paquet"`);
- **sépare les imports en quatre bacs** : stdlib (via `sys.stdlib_module_names`, la liste du langage), **tiers** (ce qui a un équivalent crate à envisager), **helpers du dépôt** (tiges des `.py`/`.lean` suivis par git — jamais une liste en dur), et **imports Lean** (`Mathlib` et modules de série dans les carnets Python/Lean mixtes) ;
- compte **par carnet distinct** (un module compté une fois par carnet, même importé dans plusieurs cellules), **par série** (répertoire de premier niveau).

> **Reserve de lecture** : la séparation tiers / local est structurelle. Un package PyPI qui porterait le **même nom** qu'un module local du dépôt serait compté local (faux négatif tiers). C'est le seul angle mort connu de l'organe ; il est négligeable au corpus (aucun tel conflit mesuré sur les bibliothèques significatives) et se verifie série par serie au pli 2.

## Le recensement mesuré

Synthèse par série (corpus du 2026-11-14, `origin/main` = `24e8257832c`). Les « Top » sont les trois bibliothèques les plus répandues. Le détail complet par série est produit par l'organe ci-dessus.

| Série | Carnets | Py (3e partie) | C# (nuget) | Top Python | Top C# |
|---|---:|---:|---:|---|---|
| SymbolicAI | 411 | 241 | 47 | `matplotlib`(82), `numpy`(65), `jpype`(27) | `IKVM`(19), `IKVM.Image`(17), `dotNetRDF`(15) |
| GenAI | 310 | 252 | 14 | `numpy`(140), `dotenv`(132), `matplotlib`(120) | `Microsoft.SemanticKernel`(3), `OpenTelemetry`(2) |
| QuantConnect | 237 | 230 | 0 | `numpy`(214), `pandas`(192), `matplotlib`(166) | — |
| Search | 171 | 88 | 56 | `numpy`(69), `matplotlib`(68), `ortools`(33) | `Google.OrTools`(20), `pythonnet`(11), `SkiaSharp`(11) |
| ML | 143 | 120 | 13 | `numpy`(106), `matplotlib`(81), `sklearn`(56) | `Microsoft.ML`(11), `PythonNet`(3), `MathNet.Numerics`(2) |
| GameTheory | 142 | 84 | 12 | `numpy`(71), `matplotlib`(48), `scipy`(17) | `pythonnet`(6), `MathNet.Numerics`(2), `QuikGraph`(2) |
| IIT | 114 | 109 | 0 | `numpy`(102), `ict`(96), `matplotlib`(77) | — |
| Probas | 93 | 59 | 29 | `numpy`(58), `matplotlib`(49), `pymc`(32) | `Microsoft.ML.Probabilistic`(28) |
| RL | 40 | 38 | 0 | `numpy`(35), `matplotlib`(30), `torch`(23) | — |
| Sudoku | 39 | 19 | 12 | `numpy`(12), `matplotlib`(8), `mealpy`(2) | `GeneticSharp`(3), `pythonnet`(2), `Google.OrTools`(2) |
| Complexity | 27 | 17 | 0 | `numpy`(13), `matplotlib`(9), `pandas`(1) | — |
| NLP | 13 | 11 | 1 | `matplotlib`(8), `numpy`(7), `pandas`(3) | `pythonnet`(1) |
| Physique | 12 | 12 | 0 | `numpy`(9), `matplotlib`(6), `mpmath`(5) | — |
| Compression | 11 | 7 | 0 | `matplotlib`(7), `numpy`(3), `lz4`(1) | — |
| CaseStudies | 6 | 6 | 0 | `numpy`(6), `pandas`(4), `seaborn`(4) | — |

## Table de correspondance, série par série

**Pour Search, Sudoku et GameTheory, la référence est la section [Correspondance qualifiée](#correspondance-qualifiée--stations-1-à-3)** : cible, version, licence et preuve exécutée, bibliothèque par bibliothèque. Les tables ci-dessous gardent le relevé de départ.

**Statut du pli (honnête).** La colonne « bibliothèque en usage » est **mesurée** par l'organe (ci-dessus). Les colonnes « crate Rust », « verdict » et, dans la suite, « version / date / licence / maturité » sont des **verdicts provisoires** issus du relevé préliminaire de l'Epic (14/11, crates.io / docs.rs / dépôts amont) : ils **orientent** le travail, ils ne le remplacent pas. Chaque ligne se **revérifie à la source** (version + date de publication + licence lues au jour du relevé) **famille par famille, au pli 2** — c'est le travail de suivi de cette table, et la raison pour laquelle elle part en plusieurs PRs (une par grande famille).

Le noyau commun à tous les carnets Rust : **evcxr** v0.22.0 (publié 2025-08-18, MIT/Apache-2.0) — le noyau Jupyter Rust de référence. `:dep crate = "x.y"` en tête de carnet (un `:dep` ajouté plus bas recompile tout et efface les variables typées). Affichage riche via `evcxr_display` (HTML/SVG) ; `plotters` a une feature `evcxr`. **Papermill n'a pas de traducteur Rust** (pli 0 tranche le paramétrage).

### Search

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `numpy` (69) | Py | `ndarray`, `nalgebra` | natif |
| `matplotlib` (68) | Py | `plotters` (feature `evcxr`) | natif |
| `pandas` (25) | Py | `polars` | natif |
| `ortools` (33), `Google.OrTools` (20) | Py/C# | `highs` (MILP), `cp_sat` (CP-SAT) | natif partiel / implémentation brute |
| `networkx` (10) | Py | `petgraph` | natif |
| `mealpy` (10) | Py | `genetic_algorithm` | natif |
| `z3` (3), `Microsoft.Z3` (2) | Py/C# | `z3` | **natif — le point le plus fort** |
| `pychoco`, `constraint`, `pysat` (CP/SAT) | Py | `cp_sat`, `rustsat` | natif |
| `cvxpy` (3) | Py | — | implémentation brute |
| `GeneticSharp` (3) | C# | `genetic_algorithm` | natif |
| `QuikGraph` (5) | C# | `petgraph` | natif |
| `open_spiel` / `pyspiel` (2) | Py | — | hors périmètre (cf. GameTheory) |

### Sudoku

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `numpy` (12), `matplotlib` (8) | Py | `ndarray`, `plotters` | natif |
| `mealpy` (2), `pygad` (1), `simanneal` (1) | Py | `genetic_algorithm` | natif |
| `ortools` (2), `z3` (2), `Google.OrTools` (2), `Microsoft.Z3` (1) | Py/C# | `highs`, `z3` | natif |
| `jax` (1), `numpyro` (1), `torch` (1) | Py | `burn`, `candle`, `tch` | natif |
| `GeneticSharp` (3) | C# | `genetic_algorithm` | natif |
| `DlxLib` (1) | C# | `dlx` | natif |

### Complexity

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `numpy` (13), `matplotlib` (9) | Py | `ndarray`, `plotters` | natif |
| automates / hiérarchies (cœur de la série) | Py | — | **implémentation brute** (la valeur pédagogique de Rust : preuve de terminaison, sûreté mémoire) |

### SymbolicAI

**Pour les pages de SymbolicAI qui ont une version C#, la référence est la section [Correspondance qualifiée — station 4](#correspondance-qualifiée--station-4)** : cible, version, licence et preuve exécutée, bibliothèque par bibliothèque. Les tables ci-dessous gardent le relevé de départ.

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `jpype` (27) — Tweety par JPype | Py | `j4rs` (pont JVM vers Tweety) | **pont, avec réserves** |
| `z3` (27), `Microsoft.Z3` (6) | Py/C# | `z3` | **natif — le point le plus fort** |
| `rdflib` (18), `owlready2` (4), `owlrl` (4), `pyshacl` (4), `SPARQLWrapper` (1), `dotNetRDF` (15) | Py/C# | `oxigraph`, `sophia`, `horned-owl` (**LGPL-3.0**) | natif (licence LGPL à juger au cas par cas) |
| `clingo` (3), `pysat` (3), `unified_planning` (12) | Py | `rustsat`, `pddl`, `miniplan` (**EUPL-1.2**) | natif avec réserves (EUPL) |
| `argumentation_lib` (18) | Py | `argumentation` (Dung, ASPIC+ — jeune) | natif avec réserves |
| `web3` (16), `solcx` (16), `eth_*` | Py | — | **hors périmètre initial** (blockchain) |
| `IKVM` (19) | C# | `j4rs` (pont JVM) | pont |
| `Mathlib` (9, Lean) | Lean | — | hors périmètre Rust (le Lean reste Lean) |

### Probas

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `pymc` (32), `pytensor` (17), `arviz` (32), `pyro` (1) | Py | `statrs`, `rv` ; **aucun PPL mûr** | **pont ou implémentation brute** |
| `Microsoft.ML.Probabilistic` (28, Infer.NET) | C# | — (aucun équivalent) | **implémentation brute** |
| `dowhy` (8) | Py | — | hors périmètre |

### ML

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `numpy` (106), `matplotlib` (81) | Py | `ndarray`, `plotters` | natif |
| `sklearn` (56) | Py | `linfa`, `smartcore` | natif (sur une sélection de sujets) |
| `torch` (47), `torchvision` (19) | Py | `burn`, `candle`, `tch` | natif |
| `ultralytics` (5), `cv2` (4) | Py | `image`, `candle` | natif partiel |
| `xgboost` (2) | Py | — | implémentation brute |
| `Microsoft.ML` (11) | C# | — | hors périmètre (ML.NET) |
| `MathNet.Numerics` (2) | C# | `nalgebra` | natif |

### GameTheory

| Bibliothèque en usage | Lang. | Crate Rust candidat | Verdict provisoire |
|---|---|---|---|
| `nashpy` (10) | Py | `mccfr` ; **pas d'équivalent de nashpy** | **implémentation brute / pont** |
| `pyspiel` (6), `open_spiel` (3) | Py | — | hors périmètre |
| `z3` (6) | Py | `z3` | natif |
| `networkx` (6), `QuikGraph` (2) | Py/C# | `petgraph` | natif |

### Hors périmètre initial (motivé par le recensement)

| Série | Pourquoi Rust n'apporte rien ici |
|---|---|
| **QuantConnect** (237, 100 % Python : `numpy` 214, `pandas` 192) | plateforme C#/Python uniquement ; pas de crate de la plateforme |
| **GenAI** (310, écosystème Python : `openai`, `semantic_kernel`, `langchain_*`) | écosystème Python ; seuls les **clients LLM** ont un natif (`async-openai`, `rig-core`, `llama-cpp-2`) |
| **IIT** (114, `ict`/`pyphi` 96) | rien de trouvé en Rust pour la théorie de l'information intégrée |
| **RL** (40, `torch` 23) | aucune bibliothèque RL mûre en Rust |
| **PPL bayésien** (Probas) | aucun PPL mûr — voir plus haut |

## Correspondance qualifiée — stations 1 à 3

Cette section couvre un lot daté : les **98 pages** listées par les tables des issues [#32244](https://github.com/jsboige/CoursIA/issues/32244) (station 1, Sudoku, 11 pages), [#32245](https://github.com/jsboige/CoursIA/issues/32245) (station 2, Search fondations et CSP, 22 pages) et [#32246](https://github.com/jsboige/CoursIA/issues/32246) (station 3, GameTheory, 65 pages). Ce sont les pages qui, le 15 décembre 2026, avaient une version C# et pas de version Rust, moins deux pages déjà prises par [#32237](https://github.com/jsboige/CoursIA/issues/32237) (ChoixSocial-12 et GameTheory-13h). Le 23 décembre, 55 d’entre elles sont portées et fusionnées (`main` à `eb807e0c7f`). Les dossiers des trois séries contiennent plus de pages que ce lot : celles qui étaient déjà portées le 15 décembre (Sudoku-02, Sudoku-04, etc.) et celles qui n’ont pas de version C#.

La station 3 est découpée comme dans #32246 :

| Repère | Pages |
|---|---|
| 3a | GameTheory 02 à 09 (19 pages) |
| 3b | GameTheory 10 à 17 (18 pages) |
| 3c | sous-séries : SocialChoice, Dynamics, Metajeux, Coalitions, 17-MultiAgent-RL (18 pages) |
| 3d | pages écrites avec la bibliothèque standard ou `numpy` seul (10 pages) |

Chaque bibliothèque et chaque module du dépôt importés par les sources Python et C# du lot a sa ligne ci-dessous. Une dernière table ajoute les bibliothèques que seules des pages portées hors du lot emploient. Pour les bibliothèques qu’elles nomment, ces lignes **remplacent** les verdicts provisoires des tables Search, Sudoku et GameTheory plus haut.

**Lire la table.** « Pages » donne le nombre de pages **du lot** qui importent la bibliothèque, et leurs stations ; une série entière en compte souvent davantage. « Preuve exécutée » renvoie soit à une cellule d’un carnet Rust fusionné (« c. 5 » = cellule d’indice 5, exécutée sans erreur), soit à une amorce de [rust-ecosystem-amorces.md](rust-ecosystem-amorces.md), code et sortie compris. Le numéro de version est celui à épingler aujourd’hui ; quand un carnet fusionné en écrit un autre, la table [Versions à épingler](#versions-à-épingler) le dit. Les verdicts :

- **natif** : une crate rend le même service ; « bibliothèque OR-Tools requise » signale en plus une installation hors de Cargo ;
- **réécrit** : le calcul s’écrit dans la cellule avec la bibliothèque standard, parce que l’algorithme est le sujet du carnet ou qu’aucune crate ne convient ;
- **natif ou réécrit** (ou l’inverse) : les deux existent, le choix se fait page par page ;
- **sans objet** : la bibliothèque servait la plomberie de Python ou de C#, le carnet Rust n’en a pas besoin ;
- **hors périmètre** : aucune cible retenue, la raison est dans la colonne « Cible Rust ».

### Calcul, tableaux, statistique

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `numpy` | 87 (1, 2, 3a, 3b, 3c, 3d) | `Vec` et tableaux de `std` ; `ndarray` 0.17.2 pour l’algèbre matricielle | natif ou réécrit | [GameTheory-10-ForwardInduction-SPE](../../MyIA.AI.Notebooks/GameTheory/GameTheory-10-ForwardInduction-SPE-Rust.ipynb) c. 23 |
| `pandas` | 15 (1, 2, 3b, 3c) | `struct` + impression alignée (`std`) | réécrit | [MultiAgentRL-01-Asymmetric-Information](../../MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Rust.ipynb) c. 1 |
| `scipy`, par fonction : | 19 (1, 2, 3a, 3b, 3c) |  |  |  |
| — `optimize.linprog` |  | `highs` 2.4.0, ou simplexe écrit dans la cellule | natif ou réécrit | [GameTheory-04k-Equilibre-Correle](../../MyIA.AI.Notebooks/GameTheory/GameTheory-04k-Equilibre-Correle-Rust.ipynb) c. 5 ; [GameTheory-02e-IESDS-Rationalisation](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02e-IESDS-Rationalisation-Rust.ipynb) c. 19 |
| — `optimize.minimize`, `minimize_scalar` |  | `argmin` 0.11.0 + `argmin-math` 0.5 (`NelderMead`) | natif | [GameTheory-05c-KKT-Dualite-Lagrangienne](../../MyIA.AI.Notebooks/GameTheory/GameTheory-05c-KKT-Dualite-Lagrangienne-Rust.ipynb) c. 12 |
| — `optimize.linear_sum_assignment` |  | méthode hongroise écrite dans la cellule, ou `pathfinding` 4.17.0 | réécrit ou natif | [Coalitions-04-Munkres-Affectation](../../MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-04-Munkres-Affectation-Rust.ipynb) c. 6 ; [amorce pathfinding](rust-ecosystem-amorces.md#pathfinding) |
| — `stats.norm` |  | `libm` 0.2.16 (`erfc`) | natif | [GameTheory-11c-Global-Games](../../MyIA.AI.Notebooks/GameTheory/GameTheory-11c-Global-Games-Rust.ipynb) c. 5 |
| — `stats.t` |  | loi de Student écrite dans la cellule, ou `statrs` 0.19.1 | réécrit ou natif | [Dynamics-03-Sympathie-vs-Engagement](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-03-Sympathie-vs-Engagement-Rust.ipynb) c. 15 ; [amorce statrs](rust-ecosystem-amorces.md#statrs) |
| — `stats.rankdata`, `stats.wilcoxon` |  | rangs et test exact écrits dans la cellule | réécrit | [Sudoku-18b-Statistical-Comparison](../../MyIA.AI.Notebooks/Sudoku/Sudoku-18b-Statistical-Comparison-Rust.ipynb) c. 11 |
| — intégration d’une dynamique |  | Euler explicite écrit dans la cellule | réécrit | [GameTheory-14-DifferentialGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Rust.ipynb) c. 11 |
| `statsmodels`, appelé par la version C# (`pythonnet`) | 1 (1) | correction de Bonferroni écrite dans la cellule ; celle de Holm, que le C# prend à `statsmodels`, y est un exercice (c. 30) | réécrit | [Sudoku-18b-Statistical-Comparison](../../MyIA.AI.Notebooks/Sudoku/Sudoku-18b-Statistical-Comparison-Rust.ipynb) c. 20 |
| `sympy` | 1 (3a) | dérivation écrite en Markdown, valeur numérique vérifiée dans la cellule ; aucune crate de calcul formel retenue | réécrit | [GameTheory-05c-KKT-Dualite-Lagrangienne](../../MyIA.AI.Notebooks/GameTheory/GameTheory-05c-KKT-Dualite-Lagrangienne-Rust.ipynb) c. 4 |
| `MathNet.Numerics` (C#) | 6 (2, 3a, 3b, 3c) | `std`, `ndarray`, `argmin` selon la fonction (mêmes cibles que `scipy`) | natif ou réécrit | [Dynamics-01-Jeux-Repetes-Folk-Theorem](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Rust.ipynb) c. 26 ; [GameTheory-14-DifferentialGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Rust.ipynb) c. 20 |
| `torch` | 1 (3b) | couches, rétropropagation et Adam écrits dans la cellule ; `burn` 0.22.1 non retenu pour un réseau de cette taille | réécrit | [GameTheory-13f-Ataraxos-Patron](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13f-Ataraxos-Patron-Rust.ipynb) c. 6 |
| `jax`, `numpyro` | 1 (1) | Adam sur gradient analytique (`std`) | réécrit | [amorce inference](rust-ecosystem-amorces.md#inference) |
| `Microsoft.ML.Probabilistic` et son compilateur (C#) | 1 (1) | propagation de croyances écrite dans la cellule ; aucun équivalent mûr | réécrit | [amorce inference](rust-ecosystem-amorces.md#inference) |

### Figures et affichage

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `matplotlib` | 63 (1, 2, 3a, 3b, 3c) | `plotters` 0.3.7, `default-features = false`, ou SVG écrit à la main | natif ou réécrit | [GameTheory-14-DifferentialGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Rust.ipynb) c. 17 ; [ChoixSocial-07-Committees-Core](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-07-Committees-Core-Rust.ipynb) c. 14 |
| `Plotly.NET`, `ScottPlot` (C#) | 5 (1, 2, 3c) | `plotters` 0.3.7 | natif | [Dynamics-07-Equilibres-par-Simulation](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-07-Equilibres-par-Simulation-Rust.ipynb) c. 18 ; [ChoixSocial-11-Vote-Par-Approbation](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-11-Vote-Par-Approbation-Rust.ipynb) c. 23 |
| `graphviz` | 1 (2) | texte DOT écrit puis relu, ou SVG écrit à la main | réécrit | [amorce dot](rust-ecosystem-amorces.md#dot) |
| `IPython` | 2 (2, 3a) | protocole d’affichage d’evcxr (`EVCXR_BEGIN_CONTENT image/svg+xml`) | natif | [GameTheory-02-NormalForm](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Rust.ipynb) c. 24 |
| `tqdm` | 2 (3b) | aucune : un `println!` avant et après l’entraînement | sans objet | [GameTheory-13-ImperfectInfo-CFR](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) c. 25 et c. 32 |

### Graphes et automates

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `networkx` | 7 (2, 3a, 3b, 3c) | `petgraph` 0.8.3, ou structure écrite dans la cellule quand l’algorithme est le sujet | natif ou réécrit | [ChoixSocial-03-Voting-Methods](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Rust.ipynb) c. 35 ; [GameTheory-03-Topology2x2](../../MyIA.AI.Notebooks/GameTheory/GameTheory-03-Topology2x2-Rust.ipynb) c. 22 ; [CSP-03-Advanced](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-03-Advanced-Rust.ipynb) c. 59 |
| `QuikGraph` (C#) | 4 (2, 3a, 3c) | `petgraph` 0.8.3, ou structure écrite dans la cellule | natif ou réécrit | [ChoixSocial-03-Voting-Methods](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-03-Voting-Methods-Rust.ipynb) c. 35 ; [Search-02-Uninformed](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02-Uninformed-Rust.ipynb) c. 10 |
| `automata` | 1 (2) | automates finis écrits dans la cellule ; la crate `automata` 0.2.1 n’a pas été retenue | réécrit | [Automata-01-AutomatesFinis](../../MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-01-AutomatesFinis-Rust.ipynb) c. 10 |
| `dd` | 1 (1) | `biodivine-lib-bdd` 0.6.3 | natif | [amorce bdd](rust-ecosystem-amorces.md#bdd) |
| `regex` | 1 (1) | `fancy-regex` 0.21.0 (récursion et anticipation, absentes de la crate `regex`) | natif | [amorce fancy-regex](rust-ecosystem-amorces.md#fancy-regex) |

### Satisfaction, optimisation, recherche

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `z3` | 6 (1, 2, 3b, 3c) | `z3` 0.24.0, `features = ["gh-release"]` | natif | [ChoixSocial-08-Kemeny-RankedPairs-Dodgson](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-08-Kemeny-RankedPairs-Dodgson-Rust.ipynb) c. 18 |
| `Microsoft.Z3` (C#) | 7 (1, 2, 3b, 3c) | `z3` 0.24.0, `features = ["gh-release"]` | natif | [GameTheory-13e-Revision-Croyances-Adversaire](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13e-Revision-Croyances-Adversaire-Rust.ipynb) c. 6 |
| `Z3.Linq` (C#, sous-module) | 1 (1) | `z3` 0.24.0, `features = ["gh-release"]` : les contraintes s’écrivent directement, sans requête LINQ à traduire | natif | aucune page portée (Sudoku-12b) |
| `Resharp` (C#) | 1 (1) | `resharp` 0.8.2, la version Rust du même moteur : opérateurs `&` et `~`, et `_` pour « n’importe quel octet » | natif | aucune page portée (Sudoku-13) ; essai du 23 décembre : `(_*5_*)&(_*7_*)&~(_*9_*)` retient 1527 et 1257, écarte 59 et 5979 |
| `Microsoft.Automata` (C#) | 1 (1) | automate symbolique et produit écrits dans la cellule ; les expressions régulières de `z3` savent aussi produire un témoin, non essayées ici | réécrit | aucune page portée (Sudoku-13) |
| `pysat` | 2 (3c) | `rustsat` 0.7.5 + `rustsat-batsat` 0.7.5, second avis `varisat` 0.2.2 | natif | [ChoixSocial-01-Arrow-Impossibility-Theorem](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Rust.ipynb) c. 29 |
| `ortools` | 4 (1, 2) | `cp_sat` 0.4.1 (CP-SAT), `highs` 2.4.0 (linéaire et entier) | natif, bibliothèque OR-Tools requise | [CSP-04-Scheduling](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-Rust.ipynb) c. 3 |
| `Google.OrTools` (C#) | 9 (1, 2, 3a, 3c) | `cp_sat` 0.4.1, `highs` 2.4.0 | natif, bibliothèque OR-Tools requise | [Sudoku-10-CP-SAT](../../MyIA.AI.Notebooks/Sudoku/Sudoku-10-CP-SAT-Rust.ipynb) c. 11 ; [Coalitions-07-Core-LP-Nucleole](../../MyIA.AI.Notebooks/GameTheory/Coalitions/Coalitions-07-Core-LP-Nucleole-Rust.ipynb) c. 35 |
| `pulp` | 2 (2, 3a) | `highs` 2.4.0, ou énumération quand l’instance est petite | natif ou réécrit | [GameTheory-09c-Stackelberg-SecurityGame](../../MyIA.AI.Notebooks/GameTheory/GameTheory-09c-Stackelberg-SecurityGame-Rust.ipynb) c. 8 |
| `cvxpy` | 2 (2) | `clarabel` 0.11.1 (quadratique et cône du second ordre) ; le cône semi-défini de Search-09b demande la feature `sdp` et une BLAS, non essayées | natif | [amorce clarabel](rust-ecosystem-amorces.md#clarabel) |
| `constraint`, `pychoco` | 1 (2) | retour arrière et propagation écrits dans la cellule, ou `cp_sat` | réécrit | [CSP-03-Advanced](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-03-Advanced-Rust.ipynb) c. 45 |
| `jpype`, `org` (paquets Java de Choco) | 1 (1) | même cible que Choco : recherche écrite dans la cellule, ou `cp_sat` ; pont `j4rs` si le sujet est la JVM | réécrit | [CSP-03-Advanced](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-03-Advanced-Rust.ipynb) c. 20 |
| `IKVM`, `IKVM.Image` (C#) | 2 (1, 2) | même cible que Choco | réécrit | [CSP-03-Advanced](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-03-Advanced-Rust.ipynb) c. 20 |
| `mealpy` | 1 (2) | métaheuristique écrite dans la cellule, ou `genetic_algorithm` 0.28.0 | réécrit ou natif | [MGS-28-BareBonesPSO-vs-Mealpy](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/MGS-28-BareBonesPSO-vs-Mealpy-Rust.ipynb) c. 4 ; [MGS-29-GA-vs-Mealpy](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/MGS-29-GA-vs-Mealpy-Rust.ipynb) c. 6 |
| `pygad` | 1 (2) | `genetic_algorithm` 0.28.0 | natif | [MGS-29-GA-vs-Mealpy](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/MGS-29-GA-vs-Mealpy-Rust.ipynb) c. 6 |
| `GeneticSharp` (C#) | 4 (2) | `genetic_algorithm` 0.28.0 | natif | [MGS-29-GA-vs-Mealpy](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/MGS-29-GA-vs-Mealpy-Rust.ipynb) c. 6 |
| `MetaGeneticSharp` (C#, sous-module) | 2 (2) | métaheuristique écrite dans la cellule, ou `genetic_algorithm` 0.28.0 | réécrit ou natif | aucune page portée (Search-05 et Search-05b) ; même famille : [MGS-28-BareBonesPSO-vs-Mealpy](../../MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy/MGS-28-BareBonesPSO-vs-Mealpy-Rust.ipynb) c. 4 |
| `cma` | 1 (2) | stratégie d’évolution à matrice de covariance écrite dans la cellule ; `cmaes` 0.2.2 non retenue | réécrit | [amorce covariance](rust-ecosystem-amorces.md#covariance) |
| `deap` | 1 (2) | programmation génétique sur un `enum` d’expressions | réécrit | [amorce programmation-genetique](rust-ecosystem-amorces.md#programmation-genetique) |

### Théorie des jeux

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `nashpy` | 7 (3a) | énumération des supports écrite dans la cellule ; pas d’équivalent en crate | réécrit | [GameTheory-02-NormalForm-Part2](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Part2-Rust.ipynb) c. 11 |
| `pyspiel`, `open_spiel` | 5 (2, 3a, 3b) | jeu et solveur (CFR, MCCFR) écrits dans la cellule | réécrit | [GameTheory-13-ImperfectInfo-CFR](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) c. 17 ; [GameTheory-13d-Optimistic-CFR](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13d-Optimistic-CFR-Rust.ipynb) c. 3 |
| `axelrod` | 1 (3a) | stratégies en pointeurs de fonction, tournoi écrit dans la cellule | réécrit | [GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod](../../MyIA.AI.Notebooks/GameTheory/GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-Rust.ipynb) c. 13 ; [amorce tournoi](rust-ecosystem-amorces.md#tournoi) |
| `ict` (paquet du dépôt) | 1 (3a) | jeu répété et seuil d’escompte écrits dans la cellule | réécrit | [amorce tournoi](rust-ecosystem-amorces.md#tournoi) |
| `cooperative_games` (paquet du dépôt) | 3 (3b, 3c) | valeurs de Shapley écrites dans la cellule | réécrit | [GameTheory-15d-Shapley-Groupes](../../MyIA.AI.Notebooks/GameTheory/GameTheory-15d-Shapley-Groupes-Rust.ipynb) c. 13 |

### Ponts, réseau, outillage

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `pythonnet` (C#) | 14 (1, 2, 3a, 3b, 3c) | aucune : le pont C# → Python disparaît, le carnet Rust porte le calcul lui-même | sans objet | [GameTheory-13-ImperfectInfo-CFR](../../MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) c. 17 |
| `Microsoft.CodeAnalysis` (C#) | 1 (1) | aucune : il recompilait à la volée le modèle généré par Infer.NET, une cellule Rust est déjà compilée | sans objet | — |
| `requests` | 1 (3b) | `ureq` 2 (2.12.1) | natif | [amorce http](rust-ecosystem-amorces.md#http) ; [SW-03b-Operations-Avancees](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-03b-Operations-Avancees-Rust.ipynb) c. 5 |
| `openai` | 1 (2) | aucune crate retenue : clé d’API et réseau exigés, page Search-05e à traiter à part | hors périmètre | — |

### Modules du dépôt importés par les sources

Ces modules Python n’ont pas de crate équivalente : le carnet Rust porte lui-même la partie dont il se sert.

| Module | Pages | Cible Rust | Preuve exécutée |
|---|---|---|---|
| `automata_core` | 1 (2) | automates finis écrits dans la cellule | [Automata-01-AutomatesFinis](../../MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/Automata-01-AutomatesFinis-Rust.ipynb) c. 10 |
| `bayesian_equilibria` | 1 (3b) | jeu bayésien et test d’équilibre écrits dans la cellule | [GameTheory-11-BayesianGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-11-BayesianGames-Rust.ipynb) c. 7 |
| `corpus` | 3 (1) | lecture du corpus écrite dans la cellule | [Sudoku-22-SymmetryDistribution](../../MyIA.AI.Notebooks/Sudoku/Sudoku-22-SymmetryDistribution-Rust.ipynb) c. 3 |
| `symmetry` | 1 (1) | symétries, forme canonique et orbites écrites dans la cellule | [Sudoku-22-SymmetryDistribution](../../MyIA.AI.Notebooks/Sudoku/Sudoku-22-SymmetryDistribution-Rust.ipynb) c. 3 |
| `count_code_sorry` | 1 (3c) | `regex` 1.13.2 et `serde_json` 1.0.154 | [ChoixSocial-06b-Mobius-Coalitions-Lean](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Rust.ipynb) c. 9 |
| `dlx_certificates` | 1 (1) | `dlx` 0.8.5 (couverture exacte) | [Sudoku-18-Comparison](../../MyIA.AI.Notebooks/Sudoku/Sudoku-18-Comparison-Rust.ipynb) c. 20 ; [Sudoku-02-DancingLinks](../../MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Rust.ipynb) c. 4 |
| `game_theory_utils` | 2 (3a) | jeu en forme normale et équilibres purs écrits dans la cellule | [GameTheory-02e-IESDS-Rationalisation](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02e-IESDS-Rationalisation-Rust.ipynb) c. 1 |
| `search_helpers` | 4 (2) | tableau et figure de comparaison écrits dans la cellule | [MultiAgentRL-01-Asymmetric-Information](../../MyIA.AI.Notebooks/GameTheory/MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Rust.ipynb) c. 1 ; [GameTheory-14-DifferentialGames](../../MyIA.AI.Notebooks/GameTheory/GameTheory-14-DifferentialGames-Rust.ipynb) c. 17 |
| `solvers` | 1 (1) | `dlx` 0.8.5 et retour arrière écrit dans la cellule | [Sudoku-18-Comparison](../../MyIA.AI.Notebooks/Sudoku/Sudoku-18-Comparison-Rust.ipynb) c. 20 |
| `generate_certified_corpus` | 1 (1) | unicité certifiée : solutions comptées avec un plafond, dans la cellule ; `dlx` 0.8.5 sait aussi les énumérer (`next_solution`), aucun carnet fusionné ne s’en sert pour compter | [Sudoku-22-SymmetryDistribution](../../MyIA.AI.Notebooks/Sudoku/Sudoku-22-SymmetryDistribution-Rust.ipynb) c. 9 |
| `inference_trace` | 1 (1) | trace d’inférence à écrire dans la cellule | aucune page portée |
| `limit_sets` | 1 (3a) | ensembles limites à écrire dans la cellule | aucune page portée |

### Bibliothèques des pages portées hors du lot

Trois bibliothèques n’apparaissent, dans ces séries, que sur des pages déjà portées le 15 décembre.

| Bibliothèque | Page | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `simanneal` | Sudoku-04 (Python) | boucle de recuit et règle de Metropolis écrites dans la cellule | réécrit | [Sudoku-04-SimulatedAnnealing](../../MyIA.AI.Notebooks/Sudoku/Sudoku-04-SimulatedAnnealing-Rust.ipynb) c. 23 |
| `DlxLib` (C#) | Sudoku-02 | `dlx` 0.8.5 | natif | [Sudoku-02-DancingLinks](../../MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Rust.ipynb) c. 4 |
| `Microsoft.CodeAnalysis.CSharp.Scripting` (C#) | Dynamics-08 | aucune : la page exécute des programmes donnés en texte, un petit interpréteur écrit dans la cellule les charge | réécrit | [Dynamics-08-Institutions-Transparentes](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-08-Institutions-Transparentes-Rust.ipynb) c. 12 |

D’autres pages des trois séries n’ont ni version C# ni version Rust. Leurs bibliothèques propres ne sont pas qualifiées ici : `gymnasium` et `pettingzoo` (GameTheory-17g), `sklearn` (GameTheory-18c), `dotenv` (Sudoku-17, GameTheory-18c), le dépôt `alexnot` (Sudoku-23). Elles le seront si ces pages entrent dans un lot.

### Versions à épingler

Versions relevées sur crates.io le 2026-12-22 ; écritures des carnets relevées le 2026-12-23 dans les 246 carnets Rust de `main` à `eb807e0c7f` et le carnet témoin de `docker-configurations/`. `resharp` a été relevé le 2026-12-23. Aucune de ces versions n’est retirée, et toutes sont sous licence MIT ou Apache-2.0. « rustc » est la version minimale déclarée ; un tiret signifie que la crate n’en déclare pas.

| Crate | Version | Publiée le | Licence | rustc | Remarque |
|---|---|---|---|---|---|
| `ndarray` | 0.17.2 | 2026-01-10 | MIT OR Apache-2.0 | 1.64 | six carnets fusionnés épinglent 0.17.2, Sudoku-00 écrit « 0.17 » ; GameTheory-02, GameTheory-22 et MGS-23 gardent la 0.16 |
| `plotters` | 0.3.7 | 2024-09-08 | MIT | — | `default-features = false`, sinon la compilation demande `fontconfig` sous WSL ; Sudoku-18 et Sudoku-18b ne l’écrivent pas ; treize carnets épinglent 0.3.7, quinze écrivent « 0.3 » |
| `petgraph` | 0.8.3 | 2025-09-30 | MIT OR Apache-2.0 | 1.64 | ChoixSocial-03 épingle 0.8.3, trois carnets écrivent « 0.8 » ; Search-01 garde la 0.7 et App-02 la 0.6 |
| `rand` | 0.9.2 | 2025-07-20 | MIT OR Apache-2.0 | 1.63 | version retenue pour les nouveaux carnets ; quatorze carnets fusionnés gardent la 0.8 ; dernière : 0.10.5 (2026-12-09) |
| `rand_distr` | 0.5.1 | 2025-02-20 | MIT OR Apache-2.0 | 1.63 | va avec `rand` 0.9 ; dernière : 0.6.0 (2026-02-10) |
| `rand_chacha` | 0.3.1 | 2021-06-09 | MIT OR Apache-2.0 | — | va avec `rand` 0.8 ; dernière : 0.10.1 (2026-12-20) |
| `argmin` | 0.11.0 | 2025-09-28 | MIT OR Apache-2.0 | — |  |
| `argmin-math` | 0.5.1 | 2025-10-02 | MIT OR Apache-2.0 | — | `features = ["vec"]` ; les deux carnets écrivent « 0.5 » |
| `libm` | 0.2.16 | 2026-01-24 | MIT | 1.63 | `erfc` pour la loi normale |
| `num-rational` | 0.4.2 | 2024-05-08 | MIT OR Apache-2.0 | 1.60 | les deux carnets écrivent « 0.4 » |
| `statrs` | 0.19.1 | 2026-08-11 | MIT | 1.89.0 |  |
| `highs` | 2.4.0 | 2026-07-09 | MIT | — | compile HiGHS depuis ses sources C++ : compilateur C++ requis |
| `cp_sat` | 0.4.1 | 2026-07-08 | Apache-2.0 | — | demande la bibliothèque OR-Tools : `ORTOOLS_PREFIX=/opt/ortools` et `RUSTFLAGS='-Clink-arg=-lprotobuf'` sous WSL ; pas d’énumération par fonction de rappel, on boucle en excluant chaque solution trouvée |
| `clarabel` | 0.11.1 | 2025-06-11 | Apache-2.0 | 1.70.0 | cône semi-défini derrière la feature `sdp`, non essayée |
| `z3` | 0.24.0 | 2026-11-20 | MIT | 1.88.0 | `features = ["gh-release"]` télécharge la bibliothèque z3 déjà compilée ; Sudoku-12 et Z3-09 écrivent 0.24.0 sans cette option ; les autres carnets de la série Z3 emploient 0.23.0 (six), 0.24.0 (Z3-11) et 0.25.0 (Z3-12) ; dernière : 0.25.1 (2026-12-23) |
| `resharp` | 0.8.2 | 2026-12-06 | MIT | 1.70 | `Regex::find_all` prend des octets (`as_bytes()`) et rend un `Result` ; aucun carnet ne l’utilise encore |
| `rustsat` | 0.7.5 | 2026-01-30 | MIT | 1.76.0 |  |
| `rustsat-batsat` | 0.7.5 | 2026-01-30 | MIT | 1.76.0 | va avec `rustsat` et `batsat` 0.6.0 |
| `batsat` | 0.6.0 | 2025-01-20 | MIT | — |  |
| `varisat` | 0.2.2 | 2020-09-09 | MIT OR Apache-2.0 | — | dernière version depuis 2020 ; sert de second avis |
| `biodivine-lib-bdd` | 0.6.3 | 2026-02-14 | MIT | 1.88.0 |  |
| `dlx` | 0.8.5 | 2025-12-13 | MIT OR Apache-2.0 | — | Sudoku-18 épingle 0.8.5, Sudoku-02 écrit « 0.8 » |
| `pathfinding` | 4.17.0 | 2026-11-30 | MIT OR Apache-2.0 | 1.88.0 |  |
| `genetic_algorithm` | 0.28.0 | 2026-10-08 | MIT OR Apache-2.0 | 1.78.0 | MGS-29 écrit « 0.28 » |
| `regex` | 1.13.2 | 2026-11-18 | MIT OR Apache-2.0 | 1.65 | ni récursion ni anticipation |
| `fancy-regex` | 0.21.0 | 2026-12-03 | MIT | 1.66 | récursion et anticipation ; dernière : 0.22.0 (2026-12-21) |
| `serde_json` | 1.0.154 | 2026-10-11 | MIT OR Apache-2.0 | 1.71 | App-02 écrit « 1.0 », SW-03b « 1 », MGS-28 épingle 1.0.145 ; dernière : 1.0.157 (2026-12-07) |
| `ureq` | 2.12.1 | 2024-12-04 | MIT OR Apache-2.0 | 1.71 | SW-03b et l’amorce http écrivent « 2 » ; la 3.x change l’API ; dernière : 3.6.0 (2026-12-05) |
| `reqwest` | 0.12.24 | 2025-10-13 | MIT OR Apache-2.0 | 1.64.0 | `default-features = false, features = ["blocking"]` ; dernière : 0.13.5 (2026-09-08) |
| `pyo3` | 0.23.5 | 2025-02-25 | MIT OR Apache-2.0 | 1.63 | pont Python, voir « Ponts » ; dernière : 0.30.1 (2026-10-14) |
| `j4rs` | 0.25.3 | 2026-11-02 | MIT OR Apache-2.0 | — | pont JVM, voir « Ponts » |

**Écartées après relevé.** `pumpkin-solver` 0.5.0 : ne compile pas sous le noyau Windows natif (22/12) : son `build.rs` construit des vérificateurs de preuve en C, et `drat-trim` y échoue sur `redefinition of 'timeval'` avec les en-têtes MinGW ; `cp_sat` couvre le même besoin. `cmaes` 0.2.2, `osqp` 1.0.1, `burn` 0.22.1 et `polars` : aucune page des stations 1 à 3 n’en a eu besoin. `burn` reste la cible proposée pour les carnets `torch` des autres séries, avec lecture des poids PyTorch ([relevé du 19/12](https://github.com/jsboige/CoursIA/issues/32250#issuecomment-7867663751)).

## Correspondance qualifiée — station 4

Cette section couvre un lot daté : les **120 pages** des huit séries de la station 4 ([définition des stations](https://github.com/jsboige/CoursIA/issues/26510#issuecomment-7727130907)) qui ont une version C# sur `main` au commit `66ec619ba4d` (23 décembre). Soixante-seize n’ont pas de version Rust et restent à porter ; les **44 autres** sont portées et fusionnées, et servent de preuve. Les huit séries sont SMT, SemanticWeb, Argumentation, Planners, ApprentissageSymbolique, SmartContracts, SymPy et Tweety. **Lean est hors du chemin Rust.** Les dossiers comptent d’autres pages, sans version C# : elles n’entrent pas dans ce lot. `main` a avancé depuis jusqu’à `fac9b12a23` (24 décembre) ; ce commit ne touche aucune des huit séries, vérifié par `git diff --stat`.

Le décompte se refait sans script, à partir du commit cité :

```bash
git ls-tree -r --name-only 66ec619ba4d > arbre.txt
grep -E '^MyIA.AI.Notebooks/(SymbolicAI/(SMT|SemanticWeb|ArgumentAnalysis|Planners|SmartContracts|SymPy|Tweety)|ML/ApprentissageSymbolique)/.*-CSharp\.ipynb$' arbre.txt \
  | sed 's/-CSharp\.ipynb$//' | sort > lot.txt          # 120 pages
grep -E -- '-Rust\.ipynb$' arbre.txt | sed 's/-Rust\.ipynb$//' | sort > rust.txt
comm -12 lot.txt rust.txt | wc -l                        # 44 pages portées
```

La station 4 se découpe ainsi, d’après le même décompte :

| Repère | Série | Pages du lot | Portées | À porter |
|---|---|---:|---:|---:|
| 4a | SMT | 42 | 9 | 33 |
| 4a | — dont la série Z3 | 24 | 9 | 15 |
| 4a | — dont Z3-Linq2Z3 | 18 | 0 | 18 |
| 4b | SemanticWeb | 16 | 10 | 6 |
| 4c | ArgumentAnalysis | 15 | 14 | 1 |
| 4d | Planners | 12 | 4 | 8 |
| 4e | ApprentissageSymbolique | 10 | 2 | 8 |
| 4f | SmartContracts | 6 | 4 | 2 |
| 4g | SymPy | 1 | 0 | 1 |
| 4h | Tweety | 18 | 1 | 17 |
| | **Total** | **120** | **44** | **76** |

Chaque bibliothèque tierce et chaque module du dépôt importés par les sources Python et C# du lot a sa ligne ci-dessous. Pour les bibliothèques qu’elles nomment, ces lignes **remplacent** les verdicts provisoires de la table SymbolicAI plus haut. Les chargements locaux des pages C# (`#r` sur un chemin, hors NuGet) entrent dans le lot pour trois familles : les trois fichiers de Z3.Linq (`ExpressionUtils.dll`, `Microsoft.Z3.dll`, `Z3.Linq.dll`, 18 pages), `Microsoft.DotNet.Interactive` (2 pages) et treize fichiers `org.tweetyproject.*.dll`, qui appartiennent au pont vers Tweety.

**Lire la table.** Les colonnes sont celles de la section précédente. « Pages » donne le nombre de pages **du lot** qui importent la bibliothèque, et leurs repères. « Preuve exécutée » renvoie à une cellule d’un carnet Rust fusionné : « c. 5 » veut dire la cellule d’indice 5, exécutée sans erreur, **qui emploie vraiment la crate** ; une directive `:dep` seule ne compte pas. Quand la preuve vient d’un carnet d’une autre station, le nom est suivi de « hors lot ». Les verdicts sont ceux de la section précédente ; une cible encore douteuse reste **à qualifier**, et une bibliothèque dont aucune page du lot n’est portée est notée **à prouver**. Aucun noyau Rust n’a été exécuté pour cette section : les preuves viennent des carnets déjà fusionnés, jamais d’une compilation faite ici.

Les 44 pages portées donnent la mesure des versions résolues : la cellule [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 4 lit le `Cargo.lock` du projet Cargo du noyau et affiche la version que Cargo a réellement choisie. La cellule [SW-10-RDFStar](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-Rust.ipynb) c. 4 se contente d’écrire les versions dans son texte : c’est une affirmation du carnet, et non une mesure.

### Solveurs et logique

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `z3` | 24 (4a, 4h) | `z3` 0.25.1, `features = ["gh-release"]` ; les carnets fusionnés écrivent 0.23.0 (six), 0.24.0 (Z3-09, Z3-11) et `=0.25.0` (Z3-12) | natif | [Z3-09-Enigme-Einstein](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-09-Enigme-Einstein-Rust.ipynb) c. 3 |
| `Microsoft.Z3` (C#) | 23 (4a) | `z3` 0.25.1, `features = ["gh-release"]` | natif | [Z3-09-Enigme-Einstein](../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/Z3-09-Enigme-Einstein-Rust.ipynb) c. 3 |
| `Z3.Linq` (C#, sous-module, chargé par un chemin) | 18 (4a) | `z3` 0.25.1 : les contraintes s’écrivent directement, sans requête LINQ à traduire | natif | à prouver (aucune page de la sous-série Z3-Linq2Z3 n’est portée) |
| `pysat` | 2 (4h) | `rustsat` 0.7.5 | natif | [ChoixSocial-01-Arrow-Impossibility-Theorem](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Rust.ipynb) c. 29 (hors lot) |
| `ortools`, `Google.OrTools` (C#) | 2 (4d) | `cp_sat` 0.4.1, `highs` 2.4.0 | natif, bibliothèque OR-Tools requise | [CSP-04-Scheduling](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-Rust.ipynb) c. 3 (hors lot) |
| `clingo` | 3 (4e) | `clingo` 0.8.0, ou les ensembles de réponses écrits dans la cellule | à qualifier | à prouver |
| `janus_swi` | 3 (4e) | `scryer-prolog` 0.10.0, ou le programme Prolog réécrit dans la cellule | à qualifier | à prouver |
| `popper` | 2 (4e) | la boucle d’apprentissage écrite dans la cellule, `clingo` 0.8.0 pour les ensembles de réponses | à qualifier | à prouver |

### Web sémantique

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `rdflib` | 14 (4b, 4e) | `oxrdf` 0.3.6, `oxttl` 0.2.6, `oxrdfxml` 0.2.6, `oxjsonld` 0.2.8 | natif | [SW-03-GraphOperations](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-03-GraphOperations-Rust.ipynb) c. 5 |
| `dotNetRDF` (C#) | 16 (4b, 4e) | les mêmes quatre crates | natif | [SW-03-GraphOperations](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-03-GraphOperations-Rust.ipynb) c. 12 ; [SW-11-KnowledgeGraphs](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Rust.ipynb) c. 2 |
| `SPARQLWrapper` | 1 (4b) | `oxigraph` 0.5.14 : la requête SPARQL s’exécute dans le processus | natif | [SW-04-SPARQL](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-04-SPARQL-Rust.ipynb) c. 4 |
| `owlready2` | 2 (4b) | `horned-owl` 5.0.0 (LGPL-3.0) | natif | [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 29 |
| `owlrl` | 4 (4b) | `reasonable` 0.4.4 : la fermeture OWL 2 RL | natif | [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 16 |
| `pyshacl` | 3 (4b) | `shacl` 0.3.50 | natif | [SW-08-SHACL](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-08-SHACL-Rust.ipynb) c. 2 ; [SW-14-Coup-Ontologique](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-14-Coup-Ontologique-Rust.ipynb) c. 7 |
| `reasonable` | 1 (4b) | `reasonable` 0.4.4, la crate du même nom | natif | [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 43 |
| `jdk4py` | 1 (4b) | aucune : le moteur de règles s’appelle dans le processus, la JVM n’est plus nécessaire | sans objet | [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 16 |

### Planification

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `unified_planning` | 8 (4d) | `pddl` 0.5.0 et `miniplan` 0.5.0, ou le modèle et la recherche écrits dans la cellule | natif ou réécrit | [Planners-02-PDDL-Basics](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-02-PDDL-Basics-Rust.ipynb) c. 10 ; [Planners-01-Introduction](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-01-Introduction-Rust.ipynb) c. 13 |
| `up_fast_downward` | 1 (4d) | Fast Downward reste un programme à installer ; `pddl` 0.5.0 et `miniplan` 0.5.0 couvrent la lecture du domaine et la recherche | à qualifier | à prouver |
| `networkx` | 3 (4b, 4d) | `petgraph` 0.8.3, ou le graphe écrit dans la cellule | natif ou réécrit | [SW-11-KnowledgeGraphs](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Rust.ipynb) c. 18 ; [Planners-03-State-Space](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Rust.ipynb) c. 9 |
| `QuikGraph` (C#) | 1 (4d) | le graphe écrit dans la cellule | réécrit | [Planners-03-State-Space](../../MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation/Planners-03-State-Space-Rust.ipynb) c. 9 |

### Apprentissage symbolique

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `sklearn` | 1 (4e) | l’information mutuelle écrite dans la cellule, formule directe | réécrit | à prouver |
| `Microsoft.ML`, `Microsoft.ML.FastTree` (C#) | 1 (4e) | `gbdt` 0.1.3 pour les arbres boostés, ou l’indicateur écrit dans la cellule | à qualifier | à prouver |
| `tensorflow` | 1 (4e) | la perte et sa descente de gradient écrites dans la cellule ; `burn`, cible déjà proposée pour les carnets `torch` | à qualifier | à prouver |
| `lernd` | 1 (4e) | l’apprentissage inductif écrit dans la cellule | à qualifier | à prouver |
| `MathNet.Numerics` (C#) | 1 (4e) | `nalgebra` 0.35.0 pour les valeurs propres ; `ndarray` 0.17.2 pour l’algèbre | natif ou réécrit | [Chaines-01](../../MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Rust.ipynb) c. 4 (hors lot), valeurs propres par `SymmetricEigen` avec `nalgebra` 0.33.3 |
| `openai` | 1 (4e) | aucune crate retenue : clé d’API et réseau exigent un service | hors périmètre | à prouver |
| `dotenv` | 1 (4e) | aucune : la clé se lit dans la cellule, sans bibliothèque | sans objet | à prouver |

### Contrats intelligents

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `web3` | 2 (4f) | `alloy` 2.9.1 pour l’appel JSON-RPC vers Ethereum | à qualifier | à prouver |
| `Nethereum.Web3` (C#) | 2 (4f) | le même client `alloy` 2.9.1 | à qualifier | à prouver |
| `solcx` | 2 (4f) | `foundry-compilers` 0.21.0 : le compilateur `solc` reste à installer à part | à qualifier | à prouver |
| `pysui` | 1 (4f) | le modèle d’objets Sui simulé dans la cellule | réécrit | [SC-21-Move-Sui](../../MyIA.AI.Notebooks/SymbolicAI/SmartContracts/05-Alternative-Chains/SC-21-Move-Sui-Rust.ipynb) c. 10 |

### Calcul, tableaux et affichage

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `numpy` | 7 (4a, 4d, 4e, 4f) | `Vec` et tableaux de `std` ; `ndarray` 0.17.2 pour l’algèbre | natif ou réécrit | [SC-08b-MEV-LP](../../MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-08b-MEV-LP-Rust.ipynb) c. 8 |
| `pandas` | 2 (4b) | `struct` ou tableau fixe, puis impression alignée | réécrit | [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 46 ; [SW-11-KnowledgeGraphs](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Rust.ipynb) c. 7 |
| `matplotlib` | 18 (4a, 4b, 4c, 4d, 4e, 4f, 4h) | la figure écrite en texte ; `plotters` 0.3.7 reste possible, mais aucun carnet fusionné de la station 4 ne l’emploie | réécrit | [Argumentation-02b-Argumentum-Cards](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-02b-Argumentum-Cards-Rust.ipynb) c. 8 ; [SW-13-Reasoners](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-13-Reasoners-Rust.ipynb) c. 46 |
| `sympy` | 1 (4g) | aucune crate de calcul formel retenue : l’expression et sa dérivation s’écrivent dans la cellule | réécrit | à prouver |
| `mpmath` | 1 (4g) | `rug` 1.30.0 (MPFR, LGPL-3.0+), ou l’arithmétique exacte écrite dans la cellule | à qualifier | à prouver |

### Ponts et plateformes

| Bibliothèque | Pages | Cible Rust | Verdict | Preuve exécutée |
|---|---|---|---|---|
| `jpype` | 11 (4c, 4h) | `j4rs` 0.25.3, le pont JVM vers Tweety | natif (pont) | [Argumentation-00-Setup-Tweety](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Rust.ipynb) c. 9 |
| `IKVM`, `IKVM.Image` (C#) | 21 et 19 (4c, 4h) | `j4rs` 0.25.3 | natif (pont) | [Argumentation-00-Setup-Tweety](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Rust.ipynb) c. 7 ; [Tweety-11-Causal](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-11-Causal-Rust.ipynb) c. 4 |
| `pythonnet` | 7 (4b, 4c, 4d, 4e) | aucune : le pont C# vers Python disparaît, le carnet Rust porte le calcul | sans objet | [Argumentation-06-JTMS](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Rust.ipynb) c. 3 |
| `Microsoft.DotNet.Interactive` (C#, chargé par un chemin) | 2 (4d) | aucune : c’est l’hôte du carnet C#, un carnet Rust n’en a pas besoin | sans objet | à prouver |
| `truststore` | 1 (4a) | aucune : l’injection du magasin de certificats est propre à Python | sans objet | à prouver |

### Modules du dépôt importés par les sources du lot

Ces modules Python n’ont pas de crate équivalente : le carnet Rust porte lui-même la partie dont il se sert.

| Module | Pages | Cible Rust | Preuve exécutée |
|---|---|---|---|
| `tweety_init` | 9 (4h) | la JVM démarre dans le carnet (`j4rs`), le module Python disparaît | [Tweety-11-Causal](../../MyIA.AI.Notebooks/SymbolicAI/Tweety/Tweety-11-Causal-Rust.ipynb) c. 4 |
| `argumentation_lib` | 5 (4c) | les cadres et leurs sémantiques sont écrits dans la cellule | [Argumentation-03b-Value-Based-AF](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03b-Value-Based-AF-Rust.ipynb) c. 2 |
| `argumentation_schemes` | 2 (4c) | les schémas et le classement sont écrits dans la cellule | [Argumentation-01b-Schemes-Walton](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-01b-Schemes-Walton-Rust.ipynb) c. 2 |
| `knowledge_base` | 2 (4c) | les faits et leur confiance sont écrits dans la cellule | [Argumentation-04b-Knowledge-Base](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04b-Knowledge-Base-Rust.ipynb) c. 2 |
| `dialogue_protocols` | 1 (4c) | les protocoles et les traces sont écrits dans la cellule | [Argumentation-04-Dialogues-Protocolises](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-04-Dialogues-Protocolises-Rust.ipynb) c. 29 |
| `communication_channels` | 1 (4c) | les canaux et leur ordre sont écrits dans la cellule | [Argumentation-07b-Communication-Channels](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07b-Communication-Channels-Rust.ipynb) c. 4 |
| `orchestration_modes` | 1 (4c) | les modes d’exécution sont écrits dans la cellule | [Argumentation-07c-Orchestration-Modes](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-07c-Orchestration-Modes-Rust.ipynb) c. 2 |
| `aima_knowledge` | 1 (4e) | le noyau de connaissance reste à écrire dans la cellule | à prouver |
| `fast_downward_backend` | 2 (4d) | `pddl` 0.5.0 et `miniplan` 0.5.0 ; Fast Downward reste un programme à installer | à prouver |
| `web3_tx` | 2 (4f) | `alloy` 2.9.1 et `foundry-compilers` 0.21.0 | à prouver |
| `z3_sudoku_core` | 1 (4a) | `z3` 0.25.1 | à prouver |

### Versions à épingler — station 4

Versions relevées sur crates.io le 2026-12-23 ; écritures des carnets relevées le même jour dans les 44 carnets Rust fusionnés du lot. « rustc » est la version minimale déclarée ; un tiret signifie que la crate n’en déclare pas. « Version » est la dernière de la ligne que les carnets écrivent, sauf mention contraire dans la remarque. Les crates déjà présentes dans la table [Versions à épingler](#versions-à-épingler) de la section précédente (`z3`, `j4rs`, `ureq`, `serde_json`) ne sont pas répétées ici : la remarque de `z3` y est mise à jour.

| Crate | Version | Publiée le | Licence | rustc | Remarque |
|---|---|---|---|---|---|
| `oxrdf` | 0.3.6 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | sept carnets écrivent « 0.3 » ; SW-13 a résolu 0.3.5 |
| `oxttl` | 0.2.6 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | sept carnets écrivent « 0.2 » ; SW-13 a résolu 0.2.5 |
| `oxrdfxml` | 0.2.6 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | trois carnets écrivent « 0.2 » ; SW-13 a résolu 0.2.5 |
| `oxjsonld` | 0.2.8 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | seul SW-10 écrit « 0.2 » ; sa version résolue n’a pas été mesurée |
| `oxrdfio` | 0.2.8 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | seul SW-13 écrit « 0.2 » ; il a résolu 0.2.7 |
| `oxigraph` | 0.5.14 | 2026-12-09 | MIT OR Apache-2.0 | 1.87 | SW-04 et SW-15 épinglent `=0.5.14` ; SW-10, SW-11 et SW-14 écrivent « 0.5 » ; les cinq le chargent sans les features par défaut, le magasin reste en mémoire |
| `shacl` | 0.3.50 | 2026-12-19 | MIT OR Apache-2.0 | — | SW-08 et SW-14 écrivent « 0.3 », sans les features par défaut |
| `rudof_rdf` | 0.3.50 | 2026-12-19 | MIT OR Apache-2.0 | — | SW-08 et SW-14 écrivent « 0.3 » |
| `reasonable` | 0.4.4 | 2026-05-28 | **BSD-3-Clause** | — | SW-13 et SW-14 écrivent « 0.4 » ; SW-13 a résolu 0.4.4 ; SW-14 demande la feature `rdf-12` ; une préversion 0.5.0-a2 existe (2026-11-23) |
| `growl` | 0.10.2 | 2026-11-10 | Apache-2.0 | — | seul SW-13 écrit « 0.10 » ; il a résolu 0.10.2 ; d’après l’en-tête du carnet, le crate est compilé en C et exige un compilateur C |
| `rustdl` | 0.4.44 | 2026-11-17 | Apache-2.0 OR MIT | 1.88 | seul SW-13 écrit « 0.4 » ; il a résolu 0.4.44 ; dernière : 0.8.0 (2026-12-22), quatre mineures plus loin, non essayée |
| `horned-owl` | 5.0.0 | 2026-11-13 | **LGPL-3.0** | 1.88 | seul SW-13 écrit « 5 » ; il a résolu 5.0.0 ; dernière : 7.1.0 (2026-12-15), deux majeures plus loin, non essayée ; `rustdl` fait coexister la 4.0.0 |
| `pddl` | 0.5.0 | 2026-11-21 | **EUPL-1.2 OR MPL-2.0** | 1.86.0 | seul Planners-02 écrit « 0.5 » ; aucune autre version en ligne |
| `miniplan` | 0.5.0 | 2026-11-28 | **EUPL-1.2** | 1.88 | seul Planners-02 écrit « 0.5 » ; aucune autre version en ligne |
| `z3-sys` | 0.14.2 | 2026-11-11 | MIT | 1.88.0 | seul Z3-12 l’épingle (`=0.14.2`, avec `z3 = "=0.25.0"`) ; le carnet y appelle l’interface C de z3 directement |
| `nalgebra` | 0.35.0 | 2026-05-24 | Apache-2.0 | 1.89.0 | cible envisagée pour SL-12b ; aucun carnet du lot ne l’emploie ; hors lot, [Chaines-01](../../MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Rust.ipynb) l’emploie en 0.33.3 |
| `gbdt` | 0.1.3 | 2024-01-24 | Apache-2.0 | — | cible envisagée pour SL-03 ; aucun carnet fusionné ne l’emploie ; dernière version publiée en 2024 |
| `alloy` | 2.9.1 | 2026-12-22 | MIT OR Apache-2.0 | 1.94.1 | cible envisagée pour SC-03 et SC-04 ; aucun carnet fusionné ne l’emploie ; demande rustc 1.94.1 |
| `foundry-compilers` | 0.21.0 | 2026-05-13 | MIT OR Apache-2.0 | 1.93 | cible envisagée pour SC-03 et SC-04 ; aucun carnet fusionné ne l’emploie |
| `clingo` | 0.8.0 | 2023-10-20 | MIT | — | cible envisagée pour SL-04, SL-06 et SL-08 ; aucun carnet fusionné ne l’emploie ; dernière version publiée en 2023 |
| `scryer-prolog` | 0.10.0 | 2025-09-27 | BSD-3-Clause | 1.85 | cible envisagée pour SL-04, SL-05 et SL-06 ; aucun carnet fusionné ne l’emploie |
| `rug` | 1.30.0 | 2026-04-27 | **LGPL-3.0+** | 1.85 | cible envisagée pour SymPy-01 ; aucun carnet fusionné ne l’emploie |

**Licences et retraits.** Trois crates employées par des carnets fusionnés sont sous copyleft et relèvent de la décision du 29/11 (#29310) : `horned-owl` (LGPL-3.0), `pddl` (EUPL-1.2 ou MPL-2.0) et `miniplan` (EUPL-1.2). Leurs lignes sont déjà dans `THIRD_PARTY_NOTICES.md`. `rug` (LGPL-3.0+) relève de la même règle et n’est employée par aucun carnet. Deux crates sont sous BSD-3-Clause, licence permissive que la règle ne nomme pas : `reasonable`, déjà employée par SW-13 et SW-14, et `scryer-prolog`, employée par aucun carnet. Aucune des versions nommées dans cette table n’est retirée.

**Un crate du dépôt.** SW-08 et SW-14 déclarent `myia_nb` par un chemin (`Config/rust/myia_nb`) : c’est une crate du dépôt, hors crates.io, elle ne porte pas de numéro de version à épingler. De même `myia_pyphi` (`Config/rust/myia_pyphi`), qui remplace la bibliothèque Python `pyphi` : c’est un portage, sous GPL-3.0-or-later comme l’original.

## Qualification de licence

Règle du pli 1 (reprise du mandat), alignée sur la décision du mainteneur du 29/11 (#29310) : **MIT et Apache-2.0 passent**. **LGPL, MPL et EUPL passent aussi**, comme **dépendance crates.io sans vendoring**, avec une ligne dans `THIRD_PARTY_NOTICES.md`. **Toute clause additionnelle** à une licence standard se lit **en entier** avant adoption et se recopie dans la table.

Crates candidats hors du couple MIT / Apache-2.0 :

| Crate | Licence | Conséquence |
|---|---|---|
| `horned-owl` (OWL) | LGPL-3.0 | **adoption levée** (#27135) — dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| `pddl` (PDDL) | EUPL-1.2 ou MPL-2.0 | **adoption levée** (#27136) — branche MPL-2.0 retenue, dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| `miniplan` (PDDL) | EUPL-1.2 | **adoption levée** (#27136) — dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| dépôts `franken_numpy` / `frankenscipy` / `franken_networkx` (J. Emanuel) | MIT + **clause additionnelle** | l'arbitrage du 15/11 (#26513) prévoyait une lecture et une décision au cas par cas ; il ne constitue pas une autorisation générale pour chaque acteur et usage. **Décision du mainteneur du 21/12** : le rider n'exclut pas les acteurs de la flotte (voir « La porte de droits, tranchée le 21/12 ») — la clause reste recopiée telle quelle pour toute redistribution |

**Une licence sans interdiction écrite ne suspend pas l'adoption** : une exclusion de territoire, une interdiction de redistribuer ou un dépôt sans licence en sont une, et le crate reste alors écarté.

### Les six projets Franken (tranche 1 de #30949, qualifiés le 2026-12-09 ; décisions révisées le 2026-12-24)

Six dépôts de J. Emanuel, tous en Rust, tous sous la **même** licence : le fichier `LICENSE` des six est byte-identique (sha256 `32a82e0a5754e72e`), une « MIT License (with OpenAI/Anthropic Rider) ». GitHub signale `spdx: NOASSERTION` pour chacun — la clause additionnelle échappe à la détection automatique, d'où la qualification manuelle ci-dessous. Sources : README, `LICENSE`, API crates.io et dernier commit de chaque dépôt, lus directement le 2026-12-09.

**Le rider commun (extraits effectifs, identiques sur les six)** :

> « "Restricted Parties" means OpenAI, L.L.C.; Anthropic, PBC; any of their respective Affiliates; and any person or entity acting directly or indirectly on behalf of, for the benefit of, or under the direction of any of the foregoing … Notwithstanding any other provision of this License, no rights are granted to any Restricted Party. … You may not provide, disclose, distribute, sublicense, sell, lease, lend, host, make available, or otherwise permit access to the Software or any derivative work … to or for any Restricted Party. For purposes of this rider, "use" includes, without limitation: copying, modifying, merging, publishing, distributing, sublicensing, selling, transferring, making available, hosting, deploying, executing, benchmarking, testing, analyzing, indexing, or incorporating the Software or any Derivative Works into any dataset, training corpus, evaluation harness, or pipeline for machine learning or other automated systems. … any distribution of the Software or any Derivative Works must include this rider provision unmodified. » (suites : cessation automatique en cas de manquement, recours équitable, définition d'« Affiliate » — texte complet dans le `LICENSE` de chaque dépôt)

**La porte de droits, tranchée le 21/12.** Le rider vise nommément OpenAI et Anthropic, leurs affiliées et certaines personnes agissant pour leur compte ; l'arbitrage du 15/11 (#26513) demandait une lecture et une décision au cas par cas, et #30949 exigeait que les droits des acteurs de la flotte soient établis avant copie, intégration, exécution ou distribution. **La décision est prise le 21/12, par le mainteneur**, relevée sur son registre vivant (Doc), relayée par le coordinateur `myia-ai-01:CoursIA` le 21/12 (message RooSync `ai01-c0394-ans-z27-ai01c2`, horodaté 18:39:42 en heure locale du siège ; relevé du Doc daté 17:29Z dans l’objet du message ; question Z27) :

> « Il s’agit d’une mauvaise interprétation, on n’a aucun lien de subordination pour OpenAI ou Anthropic, utiliser leurs modèles ne fait pas de nous leurs affiliés.  Jeff Emmanuel ne verra aucun problème à ce qu’on fasse la pub pour ses libs dans un cours pédagogique, bien au contraire. […] »

**Ce que la décision ne change pas.** Le gate a été levé par une décision du mainteneur, **pas par un amendement des licences** : le rider est présent **dès la première version du fichier `LICENSE` de chaque dépôt**. Vérifié sur l’historique : `franken_numpy` (`adb03a54`), `frankentorch` (`96b591d8`) et `frankensearch` (`9f60b71d`) le 19/02/2026, `frankenscipy` (`2888129f`) le 22/02/2026, `frankensim` (`75545998`) le 06/07/2026, `frankensympy` (`58a51060`) le 20/08/2026 — dans les six cas, le fichier est déjà le texte « MIT License (with OpenAI/Anthropic Rider) », sha256 `32a82e0a5754e72e…` (3 939 octets), identique à celui d’aujourd’hui. **Aucune licence MIT préexistante n’a été amendée pour y ajouter la clause.** La seule variante upstream relevée est `frankentorch/python/ft-python/LICENSE` (sha256 `727f2923…`), qui diffère d’un mot (« or » au lieu de « and ») et a été ajouté le 21/12 02:02Z par le commit `a0df5f5585` : c’est une variante de dépôt, pas une modification du rider.

**Ce qui reste obligatoire.** crates.io **ne déclare aucune licence** sur les 52 crates publiées (champ `license` vide) : qui lit crates.io ne voit pas le rider. Toute redistribution du code d’un crate Franken doit donc porter le **texte complet** de la licence et de sa clause, et une ligne dans `THIRD_PARTY_NOTICES.md` (règle du 29/11, #29310 : dépendance crates.io, sans vendoring). C’est fait pour `fnp-ndarray`, la seule crate retenue à ce jour (tranche 3).

| Projet | Dernier commit (2026-12-09) | Exposé public | Plateformes | Maturité mesurée | crates.io |
|---|---|---|---|---|---|
| [franken_numpy](https://github.com/Dicklesworthstone/franken_numpy) | `4cfec83` (09/12 00:18Z) | 499/499 de `numpy.__all__` via PyO3 (`fnp_python`) | build local uniquement | 11 crates, 10 sous `#![forbid(unsafe_code)]`, 9 086 `#[test]`, CI 9 gates + 42 cibles de fuzz | absent — **mesure erronée, voir la tranche 2** |
| [frankensympy](https://github.com/Dicklesworthstone/frankensympy) | `476184c` (08/12 03:37Z) | shell Python-compat sur noyau algébrique exact | build local uniquement | **pré-certification auto-déclarée** : « not a certified SymPy replacement » ; profils suivis dans `registries/claims.toml` (cible `sympy-1.14.0-cpython`) | absent — **confirmé tranche 2** |
| [frankenscipy](https://github.com/Dicklesworthstone/frankenscipy) | `461089f` (08/12 03:44Z) | 19 crates, ~753 k lignes | build local uniquement | 11 458 tests ; surface 1 531 réelle (99,5 %) / 1 498 déclarée (97,4 %) / **904 comparée (58,8 %)** sur les modules SciPy ; `forbid(unsafe_code)` workspace | absent — **mesure erronée, voir la tranche 2** |
| [frankentorch](https://github.com/Dicklesworthstone/frankentorch) | `c0d00f1` (07/12 15:13Z) | 12 crates (`ft-core` … `ft-data`) | stable Rust 1.95+ (nightly seulement pour `std::simd`) | « Absolute Parity Doctrine » (drop-in PyTorch) ; **aucune parité certifiée** ; `asupersync` 0.7 | absent — **mesure erronée, voir la tranche 2** |
| [frankensearch](https://github.com/Dicklesworthstone/frankensearch) | `f907bd1` (09/12 04:21Z) | CLI `fsfs` : recherche hybride deux étages (embedding rapide + MiniLM, BM25 + vectoriel, fusion RRF) | **Linux x86-64 GNU + Apple Silicon** ; MUSL/macos lite ; **aucune archive Windows** (exigerait la redist MSVC v14) ; glibc 2.39+ ; modèles ≈ 621 Mo | le plus actif des six (99 ★, poussé le jour de la mesure) | **publié** — `max_stable 0.8.0` (l'API le 09/12 ; le README revendique v1.13.0) |
| [frankensim](https://github.com/Dicklesworthstone/frankensim) | `2d3fcd4` (09/12 19:47Z) | 201 crates `fs-*` (179 natifs + 22 standalone) | build local uniquement | fichiers de tests d'intégration exhaustifs, 201/201 `CONTRACT.md` ; « no general CAD/CAE application or crates.io release is claimed » | absent — **confirmé tranche 2** |

**Carte par carte — décision motivée (tranche 3, le 24/12)** :

- **franken_numpy** → **retenu, en partie**. C’est la première famille Franken dont l’usage est autorisé **et** mesuré. **Retenu** : `fnp-ndarray` 0.6.0, la partie disposition (formes, strides, diffusion). Le témoin du 24/12 mesure la famille `fnp-*` contre `ndarray`, `nalgebra` et NumPy sur les mêmes entrées : **15 comparaisons conformes sur 16, 0 écart inattendu**, et les cinq métriques de disposition de `fnp-ndarray` sont **exactement** celles de NumPy et de `ndarray`, identiques entre la lecture stable et la lecture nightly. **Écarté pour raison technique** : `fnp-linalg` 0.6.0, la partie numérique, qui **exige une toolchain nightly** (`#![feature(portable_simd)]`) alors que la toolchain stable du cluster est 1.100.0. *Motif d’adoption* : la demande (numpy, 1 044 carnets) est déjà servie par `ndarray`/`nalgebra` ; l’intérêt mesuré est la parité avec NumPy sur la disposition, pas une performance ou une couverture supplémentaire. Le lot 3 (#27131, fermé le 24/12) garde `ndarray`/`nalgebra` comme crates du lot : `fnp-ndarray` est un candidat qualifié, pas un changement de lot. Le concept (calcul de strides déterministe, RNG PCG64DXSM bit-exact) reste citable dans les interprétations.
- **frankensympy** → **écarté pour raison technique**. Aucune crate publiée (confirmé en tranche 2) : rien à dépendre par crates.io, donc rien à qualifier. La série SymbolicAI porte déjà ses organes (`z3`, Lean) et l’auto-déclaration de l’auteur reste inchangée : « no compatibility profile is certified, no performance win is demonstrated, and all validated/certified gates remain open » (README). Le motif « droits » a disparu de la décision.
- **frankenscipy** → **à revoir**. 19 crates `fsci-*` publiées (tranche 2) : le motif « pas de release » est tombé, mais **la maturité reste insuffisante** (la couverture comparée des modules SciPy au pin `461089f` reste très partielle : la part exacte se lit sur le README du projet, pas ici) et **aucun témoin n’a été exécuté** pour `fsci-*` — le témoin du 24/12 porte sur `fnp-*`. Le point technique à trancher avant toute adoption est le même que pour `fnp-linalg` : l’exigence nightly, à vérifier crate par crate. Demande du corpus : 172 carnets (recensement du 13/12) ; aucun témoin ne mesure `fsci-*` contre ces carnets. Le mécanisme CASP (Condition-Aware Solver Portfolio : sélection d’algorithme pilotée par le conditionnement) reste le seul élément à citer dans les interprétations de la série SciencesCalcul.
- **frankentorch** → **écarté pour raison technique**. Le lot ML (#27134) a déjà ses organes, mesurés dans son propre fil : `candle` 0.11.1 porte le jumeau CV-01 (178 s à froid sous evcxr, PR #33917), `burn` 0.22.1 compile et tourne (575,4 s à froid) mais est laissé de côté sur le siège mesuré, et `tch` est hors périmètre. Les 9 crates `frankentorch-*` publiées ne portent aucune parité certifiée (« Absolute Parity Doctrine » sans certification), et le projet emploie `std::simd` (nightly) pour ses chemins vectoriels : aucun avantage mesuré sur ces organes.
- **frankensearch** → **à revoir**. Seul projet à usage candidat réel (recherche hybride locale pour la série Search), mais **le README est explicite : « There is no Windows archive »** (la build Windows exigerait la redist MSVC v14). **Ce siège est Windows 11 : usage direct impossible ici.** Le réexamen se fait à l’apparition d’une archive Windows/MSVC, en relisant le rider à ce stade (la clause est la même, la décision du 21/12 aussi).
- **frankensim** → **écarté pour raison technique**. 179 membres de workspace, **aucune crate publiée** : hors périmètre du recensement. Aucun carnet du dépôt ne consomme un noyau de simulation CAD/CAE (géométrie, maillage, FEM).

**Synthèse (tranche 3)** : sur les six, **un est retenu en partie** (`franken_numpy` : `fnp-ndarray` seulement, `fnp-linalg` écarté pour la toolchain nightly), **deux sont à revoir** (`frankenscipy` : maturité et toolchain ; `frankensearch` : absence d’archive Windows), **trois sont écartés** pour raison technique (`frankensympy`, `frankentorch`, `frankensim`). **Aucun blocage de droits ne subsiste** : la décision du 21/12 lève la porte pour les acteurs de la flotte, et les décisions ci-dessus ne portent plus que sur la technique et l’intérêt mesuré.

### Tranche 2 — la distribution re-mesurée (2026-12-13)

**Ce que la tranche 1 avait mal mesuré.** La colonne « crates.io » ci-dessus disait « absent » pour `franken_numpy`, `frankenscipy` et `frankentorch`. La cause est identifiée et elle est instructive : crates.io ne se query pas par projet, et **le nom du projet n'est pas le nom des crates publiées** (`franken_numpy` → `fnp-*` et `frankenpandas` ; `frankenscipy` → `fsci-*` ; `frankentorch` → `frankentorch-*`, alors que son workspace les nomme `ft-*`). Une recherche par le nom du projet répond 404, et l'absence s'en déduit à tort. Le lien fiable est inverse : crates.io porte l'URL du dépôt dans `repository`, et c'est ce champ qui rattache une crate à son projet.

**L'organe** : [rust_crate_qualification.py](../../scripts/notebook_tools/rust_crate_qualification.py) fait la mesure — il lit le manifeste racine du dépôt pour en tirer les noms de crate, interroge crates.io sur ces préfixes, et rattache chaque crate à son dépôt par `repository`. La qualification est donc rejouable, et rejouable par le maintienien comme par la flotte :

```bash
python scripts/notebook_tools/rust_crate_qualification.py \
  --projets "Dicklesworthstone/franken_numpy=numpy,Dicklesworthstone/frankenscipy=scipy,Dicklesworthstone/frankentorch=torch,Dicklesworthstone/frankensympy=sympy,Dicklesworthstone/frankensearch=ortools,Dicklesworthstone/frankensim=simulation"
```

| Projet | crates publiées | versions | téléchargements cumulés | licence déclarée sur crates.io | dernière publication | membres du workspace |
|---|---:|---|---:|---|---|---:|
| `franken_numpy` | **11** | 0.6.0 | 5 778 | aucune | 23/11 | 11 |
| `frankenscipy` | **19** | 0.5.2 | 6 223 | aucune | 29/11 | 19 |
| `frankentorch` | **9** | 0.1.0 / 0.1.1 | 98 396 | aucune | 25/08 | 14 |
| `frankensympy` | 0 | — | — | — | — | 1 |
| `frankensearch` | **13** | 0.5.0 … 1.13.0 | 104 834 | aucune | 21/11 | 14 |
| `frankensim` | 0 | — | — | — | — | 179 |

**Trois corrections, deux confirmations.**

- `franken_numpy` — « absent » devient **11 crates publiées** (`fnp-ndarray` 1 656 téléchargements, `fnp-linalg` 1 440, `frankenpandas` 807). Le motif « aucun artefact publishable » de la tranche 1 **tombe**. La décision « reporter » tient sur un autre motif, qui reste vrai : le lot numpy est déjà servi par des crates mûrs (`ndarray`, `nalgebra`), et le projet n'apporte pas d'avantage mesuré.
- `frankenscipy` — « absent » devient **19 crates publiées** (`fsci-runtime` 948 téléchargements, `fsci-fft` 761, `fsci-linalg` 723). Le motif « pas de release » **tombe**. « Reporter » tient sur la maturité : 58,8 % de surface comparée seulement, et une base de code jeune (créée le 13/02).
- `frankentorch` — « absent » devient **9 crates publiées** (`frankentorch-core` 16 485 téléchargements, `frankentorch-kernel-cpu` 16 435, quatre autres au-dessus de 16 000). Le motif « pas de publication crates.io » **tombe**. « Reporter » tient sur l'absence de parité certifiée et sur les organes déjà retenus pour la série ML (`burn`, `candle`, `tch`).
- `frankensearch` — « publié » **confirmé et étendu** : 13 crates, du satellite `frankensearch-core` (15 546 téléchargements) à `frankensearch-fsfs` en 1.13.0. Le doute de la tranche 1 (« le README revendique v1.13.0 ») est **levé** : la 1.13.0 est bien publiée.
- `frankensympy` et `frankensim` — « absent » **confirmé** : aucune crate publiée (le premier est un manifeste de paquet unique, le second un workspace de 179 membres sans release).

**Ce que la mesure ajoute : la demande du cluster.** Le recensement du corpus ([rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py), 2 563 carnets) dit ce que le cluster utiliserait :

| famille | carnets du corpus qui l'importent |
|---|---:|
| numpy | 1 044 |
| torch | 247 |
| scipy | 172 |
| ortools | 44 |
| sympy | 37 |

Mis en regard de la distribution mesurée, l'écart est net : **la demande la plus forte est servie par le projet le moins distribué** (numpy, 1 044 carnets, 1 656 téléchargements pour son crate principal), et **le projet le plus distribué répond à la plus petite demande** (`frankensearch`, 104 834 téléchargements, pour 44 carnets). L'adoption ne se décide donc pas sur le nombre de crates publiées mais sur le rapport entre la demande du corpus et la maturité de l'alternative déjà retenue — donnée que la tranche 1 ne portait pas.

**Ce que la mesure du 21/12 change, et ce qu’elle ne change pas.** La licence, elle, n’a pas bougé : les six `LICENSE` sont toujours byte-identiques (sha256 `32a82e0a5754e72e…`), GitHub les classe toujours `NOASSERTION`, et crates.io **ne déclare aucune licence sur les 52 crates publiées** (champ `license` vide) : qui lit crates.io ne voit pas le rider. Ce qui change, c’est la **lecture des droits** : la décision du mainteneur du 21/12 (relevée plus haut) écarte le rider pour les acteurs de la flotte, et un témoin d’exécution devient possible — il a été exécuté le 24/12 (tranche 3). Les six verdicts de l’organe ne sont donc plus `REPORT` au seul titre des droits ; ils suivent la décision motivée de chaque projet.

### Tranche 3 — le témoin d'exécution (2026-12-24)

**Ce qui est mesuré.** Un témoin Rust de la famille `fnp-*` (FrankenNumPy), exécuté sur la machine du siège, comparé à la bibliothèque source (NumPy) et aux alternatives déjà retenues (`nalgebra`, `ndarray`) **sur les mêmes entrées** : [`scripts/notebook_tools/franken_witness/`](../../scripts/notebook_tools/franken_witness/) — crate `franken_witness`, entrées [`entrees.txt`](../../scripts/notebook_tools/franken_witness/entrees.txt), sortie réelle [`sortie_temoin.txt`](../../scripts/notebook_tools/franken_witness/sortie_temoin.txt), comparateur [`run_witness.py`](../../scripts/notebook_tools/franken_witness/run_witness.py).

```bash
python -I scripts/notebook_tools/franken_witness/run_witness.py \
  --cargo <chemin vers cargo> --rapport scripts/notebook_tools/franken_witness/sortie_temoin.txt
```

**Toolchains mesurées** : `rustc` stable **1.100.0** (la toolchain des carnets Rust du cluster) et `rustc` **1.103.0-nightly**, NumPy **2.5.3** (Python 3.13.16). Les deux lectures sont nécessaires : `fnp-ndarray` (partie disposition) compile en stable, `fnp-linalg` (partie numérique) **exige** nightly (`#![feature(portable_simd)]`, erreur `E0554` en stable) — c’est un **résultat de mesure**, pas une préférence.

**Tolérances déclarées** : relative et absolue 1e-12 pour les valeurs ordinaires, 1e-9 pour les valeurs spectrales (valeurs propres, valeurs singulières), exactitude pour les strides et les formes. La disposition des matrices est déclarée source par source (`fnp` et NumPy en rangée-major, `nalgebra` en colonne-major) : le comparateur la réconcilie avant de comparer.

**Résultats** : 16 comparaisons, **15 conformes, 0 écart inattendu, 1 divergence déclarée**.

- **témoins positifs** — résolution LU d’un système 4x4 (identique à NumPy au bit près), déterminant, valeurs propres d’une matrice symétrique définie positive, facteur de Cholesky (identique à NumPy), norme de Frobenius, moindres carrés d’un système surdimensionné (écart relatif 9,5e-16), valeurs singulières d’une matrice 4x3 (écart relatif 1,0e-15) ; côté disposition, la diffusion, les strides en ordre C et F et les strides de la vue diffusée sont **exactement** ceux de NumPy ;
- **témoins négatifs** — trois refus effectifs, chacun dans les trois implémentations : système singulier (`fnp` : `linalg_solver_singularity`, NumPy : `LinAlgError`), matrice non définie positive (`fnp` : `linalg_cholesky_contract_violation`, NumPy : `LinAlgError`), second membre de longueur fausse (`fnp` : `linalg_shape_contract_violation`, NumPy : `ValueError`) ;
- **cas limite déclaré** — une matrice non symétrique lue par une routine symétrique : NumPy et `nalgebra` lisent le triangle inférieur, `fnp-linalg` lit la matrice entière ; l’écart est **reporté, pas masqué** (écart relatif 9,8e-01).

**Ce que le témoin ne dit pas.** Il mesure sept métriques numériques (treize mesures) et cinq métriques de disposition, sur des matrices de 2x2 à 5x3 : il n’établit ni la parité complète de `numpy.__all__` (499/499 revendiquée par l’auteur), ni la performance, ni la conformité de l’API Python. Il n’établit pas non plus que `fnp-linalg` convienne à un carnet du dépôt : cette crate exige nightly, et c’est pourquoi elle est écartée.

**L’organe de qualification, rejoué le 24/12.** [rust_crate_qualification.py](../../scripts/notebook_tools/rust_crate_qualification.py) rend désormais `RETESTER` pour les quatre projets publiés, et `REPORT` — au motif « aucun crate publié » — pour `frankensympy` et `frankensim` :

| projet | crates publiées | verdict (porte levée) | verdict (lecture stricte, `--rider-bloquant`) |
|---|---:|---|---|
| `franken_numpy` | 11 | `RETESTER` | `REPORT` |
| `frankenscipy` | 19 | `RETESTER` | `REPORT` |
| `frankentorch` | 9 | `RETESTER` | `REPORT` |
| `frankensearch` | 13 | `RETESTER` | `REPORT` |
| `frankensympy` | 0 | `REPORT` | `REPORT` |
| `frankensim` | 0 | `REPORT` | `REPORT` |

Les deux lectures sont rejouables : `--rider-bloquant` rend celle d’avant le 21/12, sans toucher au code.

## Ponts

Les trois ponts ont été essayés dans une cellule evcxr, en décembre 2026. Un carnet n'y recourt que si la bibliothèque étrangère, ou le service, est elle-même son sujet ; sinon il réécrit le calcul.

- **pyo3** (pont Python) — **tient, au prix d'une installation dédiée**. Mesuré le 15/12 sous WSL avec `pyo3` 0.23.5 : `math.sqrt(81)` rend `Ok(9.0)`, un module absent est bien signalé ([relevé](https://github.com/jsboige/CoursIA/issues/32250#issuecomment-7732368487)), et `nashpy` 0.0.41 rend l'équilibre mixte (0.5, 0.5) du jeu *matching pennies* ([relevé](https://github.com/jsboige/CoursIA/issues/32250#issuecomment-7732523333)). Deux conditions : exposer au noyau le `site-packages` d'un environnement virtuel, et charger `libpython3.12` avec `RTLD_GLOBAL` avant tout import. Sans ce chargement, `import numpy` échoue sur `undefined symbol PyObject_SelfIter` ; le même genre d'erreur que [pyo3#2000](https://github.com/PyO3/pyo3/issues/2000), ticket fermé. Pas essayé sous Windows natif.
- **j4rs** (pont JVM) — **tient sous Windows natif**. Le seul chemin vers Tweety sans réécrire. Avec `j4rs` 0.25.3, JDK 17 et Tweety 1.30, [Argumentation-00-Setup-Tweety](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Rust.ipynb) démarre la JVM (cellule 7) puis interroge `SimplePlReasoner` (cellule 9) : de `rain ⇒ wet` et `rain`, il conclut `wet` et pas `!wet`.
- **HTTP** — **tient**. Avec `ureq` 2 (`:dep ureq = "2"`), une cellule interroge le service [tts-api](../../docker-configurations/services/tts-api/README.md) du dépôt : `/health` et `/v1/models` répondent 200, une route absente rend 404, un port fermé rend `ConnectionFailed` ([amorce](rust-ecosystem-amorces.md#http)). `reqwest` 0.12.24 a passé le même essai le 15/12 sur un serveur local ([relevé](https://github.com/jsboige/CoursIA/issues/32250#issuecomment-7732649999)). Ni HTTPS ni authentification n'ont été essayés par ces deux relevés ; [SW-03b-Operations-Avancees](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-03b-Operations-Avancees-Rust.ipynb) lit DBpedia en HTTPS avec `ureq`.
- **z3 natif** : `z3` en Rust est l'organe natif — pas de pont.

## Écueils de traduction par domaine

Ce qui change entre Python, C# et Rust, et que le carnet **doit enseigner, pas cacher** (matière des interprétations des jumeaux Rust, d'après l'expérience de portage de Khaja Hussain) :

- **propriété et emprunts** dans les structures de graphe (`petgraph`) — l'état partagé devient explicite (`Arc<Mutex<HashMap>>`) ; la lutte avec le vérificateur d'emprunts dure quelques semaines, puis laisse un meilleur modèle mental ;
- **génériques numériques** sans surcharge d'opérateurs implicite — les opérateurs numériques ne sont pas surchargés par défaut en Rust ;
- **graines aléatoires et reproductibilité** — l'aléatoire est un type (`StdRng`), la graine se gère explicitement, graine par graine ;
- **`Result` à la place des exceptions** — `Result` interdit l'exception d'arrière-plan avalée en silence.

## Sources consultées

- **L'organe** : [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) — le recensement est reproducible par la commande citée en tête (corpus du 2026-11-14, `origin/main` = `24e8257832c`).
- **L'organe de qualification** : [rust_crate_qualification.py](../../scripts/notebook_tools/rust_crate_qualification.py) — mesure la distribution, la licence et la maturité d'un projet Rust sans exécuter son code ; réintroduit par la tranche 2 (2026-12-13), verdicts revus par la tranche 3 (2026-12-24).
- **La décision du mainteneur du 21/12** : registre vivant du mainteneur (Doc), question Z27 « Rust : la licence des six projets « franken » exclut les agents de la flotte » ; réponse relevée sur le Doc (relevé du 21/12 17:29Z) et relayée par le coordinateur `myia-ai-01:CoursIA` (message RooSync `ai01-c0394-ans-z27-ai01c2`, horodaté 18:39:42 en heure locale du siège). Le fil GitHub ne porte pas cette réponse : elle n'est pas dans les issues.
- **Le témoin d'exécution** : [`scripts/notebook_tools/franken_witness/`](../../scripts/notebook_tools/franken_witness/) — crate `franken_witness`, entrées `entrees.txt`, sortie réelle `sortie_temoin.txt` (24/12 ; toolchains stable 1.100.0 et nightly 1.103.0, NumPy 2.5.3) ; le comparateur et ses tolérances sont dans `run_witness.py`.
- **Les six licences Franken** : texte intégral lu à la source (`LICENSE` de chaque dépôt, tête épinglée du 13/12) ; copies de travail archivées dans le gisement bibliographique partagé du cluster, hors dépôt (le dépôt est public).
- **Le relevé préliminaire par domaine** : body de l'[Epic #26510](https://github.com/jsboige/CoursIA/issues/26510) (crates.io, docs.rs, dépôts amont, relevé du 14/11).
- **J. Emanuel (Dicklesworthstone)** — [github.com/Dicklesworthstone](https://github.com/Dicklesworthstone) : `franken_numpy`, `frankenscipy`, `franken_networkx` (harnais de conformité différentielle — la forme que doit prendre la garde de parité à trois langues, pli 3).
- **Khaja Hussain**, *What Switching From C# to Rust Actually Taught Me* (dev.to, 2026-07-11) — copie archivée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Teaching Materials\2026 - Khaja Hussain - What Switching From C# to Rust Actually Taught Me.html`.
- **pyo3#2000** — [github.com/PyO3/pyo3/issues/2000](https://github.com/PyO3/pyo3/issues/2000) (fragilité du pont dans evcxr).

## Ce qui reste (suivi du pli 1, par famille)

Cette première tranche livre le **socle mesuré** (le recensement, ci-dessus) et la **table de correspondance orientée** (crates candidats + verdicts provisoires). Il reste, **famille par famille** et porteur par l'issue du pli 2 :

1. **revérifier chaque crate à la source** — version, date de publication, licence, maturité (production / utilisable / expérimental / abandonné) lues au jour du relevé, pour chaque ligne de la table. **Fait pour les stations 1 à 4** (section « Correspondance qualifiée ») ; reste les stations 5 à 7 ; l'organe de qualification le fait désormais pour un projet entier (tranche 2) ;
2. **compléter les verbatims de licence** des crates sous LGPL/MPL/EUPL ou clause additionnelle ;
3. **ponts** : essayés tous les trois dans evcxr (section « Ponts »), et `z3` natif est en service dans les carnets fusionnés. Reste `pyo3` sous Windows natif, si une page en a besoin ;
4. **lister les sources consultées par famille** avec URL et date ;
5. **rider : porte tranchée le 21/12, clause à escorter** — la décision du mainteneur du 21/12 lève la porte pour les acteurs de la flotte ; ce qui reste n’est pas une autorisation de plus, mais **l’escorte de la clause** : toute redistribution du code d’un crate Franken porte le texte complet de la licence et de son rider, plus une ligne dans `THIRD_PARTY_NOTICES.md` (déjà fait pour `fnp-ndarray`), et la lecture de `fnp-linalg` reste à faire avant d’envisager un témoin numérique (toolchain nightly).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
