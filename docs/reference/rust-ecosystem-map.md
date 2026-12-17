# Carte de l'écosystème Rust — correspondance bibliothèques → crates, série par série

> REFERENCE — vivante — dernière révision 2026-12-16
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

## Qualification de licence

Règle du pli 1 (reprise du mandat), alignée sur la décision du mainteneur du 29/11 (#29310) : **MIT et Apache-2.0 passent**. **LGPL, MPL et EUPL passent aussi**, comme **dépendance crates.io sans vendoring**, avec une ligne dans `THIRD_PARTY_NOTICES.md`. **Toute clause additionnelle** à une licence standard se lit **en entier** avant adoption et se recopie dans la table.

Crates candidats hors du couple MIT / Apache-2.0 :

| Crate | Licence | Conséquence |
|---|---|---|
| `horned-owl` (OWL) | LGPL-3.0 | **adoption levée** (#27135) — dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| `pddl` (PDDL) | EUPL-1.2 ou MPL-2.0 | **adoption levée** (#27136) — branche MPL-2.0 retenue, dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| `miniplan` (PDDL) | EUPL-1.2 | **adoption levée** (#27136) — dépendance crates.io, sans vendoring, ligne dans `THIRD_PARTY_NOTICES.md` |
| dépôts `franken_numpy` / `frankenscipy` / `franken_networkx` (J. Emanuel) | MIT + **clause additionnelle** | la clause **ne suspend pas l'adoption** (arbitrage du mainteneur du 15/11, #26513) — elle se lit en entier, et le crate s'adopte au cas par cas sur cette lecture |

**Une licence sans interdiction écrite ne suspend pas l'adoption** : une exclusion de territoire, une interdiction de redistribuer ou un dépôt sans licence en sont une, et le crate reste alors écarté.

### Les six projets Franken (tranche 1 de #30949, qualifiés le 2026-12-09)

Six dépôts de J. Emanuel, tous en Rust, tous sous la **même** licence : le fichier `LICENSE` des six est byte-identique (sha256 `32a82e0a5754e72e`), une « MIT License (with OpenAI/Anthropic Rider) ». GitHub signale `spdx: NOASSERTION` pour chacun — la clause additionnelle échappe à la détection automatique, d'où la qualification manuelle ci-dessous. Sources : README, `LICENSE`, API crates.io et dernier commit de chaque dépôt, lus directement le 2026-12-09.

**Le rider commun (extraits effectifs, identiques sur les six)** :

> « "Restricted Parties" means OpenAI, L.L.C.; Anthropic, PBC; any of their respective Affiliates; and any person or entity acting directly or indirectly on behalf of, for the benefit of, or under the direction of any of the foregoing … Notwithstanding any other provision of this License, no rights are granted to any Restricted Party. … You may not provide, disclose, distribute, sublicense, sell, lease, lend, host, make available, or otherwise permit access to the Software or any derivative work … to or for any Restricted Party. For purposes of this rider, "use" includes, without limitation: copying, modifying, merging, publishing, distributing, sublicensing, selling, transferring, making available, hosting, deploying, executing, benchmarking, testing, analyzing, indexing, or incorporating the Software or any Derivative Works into any dataset, training corpus, evaluation harness, or pipeline for machine learning or other automated systems. … any distribution of the Software or any Derivative Works must include this rider provision unmodified. » (suites : cessation automatique en cas de manquement, recours équitable, définition d'« Affiliate » — texte complet dans le `LICENSE` de chaque dépôt)

**Lecture des droits retenue** : le rider vise nommément OpenAI et Anthropic, leurs affiliées et quiconque agit pour leur compte ; il ne vise pas la lane CoursIA ni la flotte d'agents de ce dépôt. L'arbitrage du mainteneur du 15/11 (#26513, table ci-dessus) a déjà tranché que la clause **ne suspend pas l'adoption**. La **lecture documentaire** n'est donc pas bloquée — c'est ce que font les six cartes ci-dessous. **Ce qui est bloquant** : le **témoin d'exécution**. Exécuter ces projets dans un contexte d'agent (extraction, benchmarking, incorporation à un pipeline) tombe sous le champ du rider pour les parties nommées, et les droits **ne sont pas établis pour les agents de cette flotte** : c'est la justification explicite exigée par le critère 2 de #30949 (« preuve d'exécution … ou justification explicite si les droits empêchent l'expérience »). Chaque carte le marque.

| Projet | Dernier commit (2026-12-09) | Exposé public | Plateformes | Maturité mesurée | crates.io |
|---|---|---|---|---|---|
| [franken_numpy](https://github.com/Dicklesworthstone/franken_numpy) | `4cfec83` (09/12 00:18Z) | 499/499 de `numpy.__all__` via PyO3 (`fnp_python`) | build local uniquement | 11 crates, 10 sous `#![forbid(unsafe_code)]`, 9 086 `#[test]`, CI 9 gates + 42 cibles de fuzz | absent — **mesure erronée, voir la tranche 2** |
| [frankensympy](https://github.com/Dicklesworthstone/frankensympy) | `476184c` (08/12 03:37Z) | shell Python-compat sur noyau algébrique exact | build local uniquement | **pré-certification auto-déclarée** : « not a certified SymPy replacement » ; profils suivis dans `registries/claims.toml` (cible `sympy-1.14.0-cpython`) | absent — **confirmé tranche 2** |
| [frankenscipy](https://github.com/Dicklesworthstone/frankenscipy) | `461089f` (08/12 03:44Z) | 19 crates, ~753 k lignes | build local uniquement | 11 458 tests ; surface 1 531 réelle (99,5 %) / 1 498 déclarée (97,4 %) / **904 comparée (58,8 %)** sur les modules SciPy ; `forbid(unsafe_code)` workspace | absent — **mesure erronée, voir la tranche 2** |
| [frankentorch](https://github.com/Dicklesworthstone/frankentorch) | `c0d00f1` (07/12 15:13Z) | 12 crates (`ft-core` … `ft-data`) | stable Rust 1.95+ (nightly seulement pour `std::simd`) | « Absolute Parity Doctrine » (drop-in PyTorch) ; **aucune parité certifiée** ; `asupersync` 0.7 | absent — **mesure erronée, voir la tranche 2** |
| [frankensearch](https://github.com/Dicklesworthstone/frankensearch) | `f907bd1` (09/12 04:21Z) | CLI `fsfs` : recherche hybride deux étages (embedding rapide + MiniLM, BM25 + vectoriel, fusion RRF) | **Linux x86-64 GNU + Apple Silicon** ; MUSL/macos lite ; **aucune archive Windows** (exigerait la redist MSVC v14) ; glibc 2.39+ ; modèles ≈ 621 Mo | le plus actif des six (99 ★, poussé le jour de la mesure) | **publié** — `max_stable 0.8.0` (l'API le 09/12 ; le README revendique v1.13.0) |
| [frankensim](https://github.com/Dicklesworthstone/frankensim) | `2d3fcd4` (09/12 19:47Z) | 201 crates `fs-*` (179 natifs + 22 standalone) | build local uniquement | fichiers de tests d'intégration exhaustifs, 201/201 `CONTRACT.md` ; « no general CAD/CAE application or crates.io release is claimed » | absent — **confirmé tranche 2** |

**Carte par carte — décision motivée** :

- **franken_numpy** → **reporter** (lot 3 de #27131). Le lot numpy est déjà servi par des crates mûrs (`ndarray`, `nalgebra`) ; ici, 499/499 de l'API mais **aucun artefact publishable** (build local uniquement, pas de publication PyPI/crates.io) : non adoptable comme dépendance de carnet. Le concept (calcul de strides déterministe, RNG PCG64DXSM bit-exact) est citable dans les interprétations. *Droits : non établis pour les agents (rider) — bloquant pour tout témoin d'exécution.*
- **frankensympy** → **écarter**. Auto-déclaré pré-certification : « no compatibility profile is certified, no performance win is demonstrated, and all validated/certified gates remain open » (README). 4 ★. La série SymbolicAI porte déjà ses propres organes (Z3, Lean) ; rien à y gagner pour l'instant. *Droits : idem — bloquant pour l'exécution.*
- **frankenscipy** → **reporter**. 58,8 % de surface seulement comparée, nightly 2024, pas de release : la maturité n'est pas atteinte. Le mécanisme CASP (Condition-Aware Solver Portfolio : sélection d'algorithme pilotée par le conditionnement) est le seul élément à citer dans les interprétations de la série SciencesCalcul. *Droits : idem — bloquant pour l'exécution.*
- **frankentorch** → **reporter**. La série ML est déjà portée par `burn`/`candle`/`tch` (#27134) ; « Absolute Parity Doctrine » sans parité certifiée, pas de publication crates.io : pas d'avantage mesurable sur les organes existants. *Droits : idem — bloquant pour l'exécution.*
- **frankensearch** → **reporter, avec re-examen**. Le seul des six publié sur crates.io (0.8.0) et le plus actif ; mais le README est explicite : « There is no Windows archive » (la build Windows exigerait la redist MSVC v14). **Ce siège est Windows 11 : usage direct impossible ici** — c'est le seul des six qui a un usage candidat (recherche hybride locale pour la série Search) ; le re-examiner au moment où une archive Windows/MSVC apparaîtra, en relisant le rider à ce stade. *Droits : idem — bloquant pour l'exécution.*
- **frankensim** → **écarter**. Aucun carnet du dépôt ne consomme un noyau de simulation CAD/CAE (géométrie, maillage, FEM) ; workspace source de 201 crates sans release : hors périmètre du recensement. *Droits : idem — bloquant pour l'exécution.*

**Synthèse** : sur les six, un seul a un usage candidat mesurable (frankensearch, en attente d'une archive Windows) ; les quatre autres sont reportés vers les lots qu'ils serviraient (#27131, #27134) où des crates mûrs tiennent déjà ; deux sont écartés (maturité auto-déclarée insuffisante ou absence de consommateur). Le rider n'entrave aucune de ces décisions documentaires ; il bloque **seulement** le témoin d'exécution, tant que les droits des agents de la flotte ne sont pas établis.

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

**Ce que la mesure ne change pas : le rider.** Les six licences sont toujours byte-identiques (sha256 `32a82e0a5754e72e…`), GitHub les classe toujours `NOASSERTION`, et crates.io **ne déclare aucune licence sur les 52 crates publiées** (champ `license` vide) : qui lit crates.io ne voit pas le rider. La porte reste donc fermée aux acteurs automatisés ; le témoin d'exécution reste réservé au maintienien humain, ou à une autorisation écrite de l'auteur nommant les acteurs et les usages autorisés. Les six verdicts de l'organe restent `REPORT` (adoption reportée) ; la finesse « reporter / écarter » de la tranche 1 vient de l'analyse de maturité et de consommateur, qui n'a pas bougé.

## Ponts

Pour chaque domaine sans crate mûr, dire si un pont tient et si une implémentation brute est raisonnable :

- **pyo3** (pont Python) : **fragile dans evcxr** — un import de module Python a déjà échoué depuis une cellule evcxr alors qu'il passait sous `cargo run` ([pyo3#2000](https://github.com/PyO3/pyo3/issues/2000), ticket fermé depuis). **Re tester le pont pyo3 dans evcxr avant de le recommander** (pli 0 / pli 2).
- **j4rs** (pont JVM) : pour Tweety (`jpype`/`IKVM` → Tweety en Rust). C'est le seul chemin vers Tweety sans réécrire.
- **z3 natif** : `z3` en Rust est l'organe natif — pas de pont.

## Écueils de traduction par domaine

Ce qui change entre Python, C# et Rust, et que le carnet **doit enseigner, pas cacher** (matière des interprétations des jumeaux Rust, d'après l'expérience de portage de Khaja Hussain) :

- **propriété et emprunts** dans les structures de graphe (`petgraph`) — l'état partagé devient explicite (`Arc<Mutex<HashMap>>`) ; la lutte avec le vérificateur d'emprunts dure quelques semaines, puis laisse un meilleur modèle mental ;
- **génériques numériques** sans surcharge d'opérateurs implicite — les opérateurs numériques ne sont pas surchargés par défaut en Rust ;
- **graines aléatoires et reproductibilité** — l'aléatoire est un type (`StdRng`), la graine se gère explicitement, graine par graine ;
- **`Result` à la place des exceptions** — `Result` interdit l'exception d'arrière-plan avalée en silence.

## Sources consultées

- **L'organe** : [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) — le recensement est reproducible par la commande citée en tête (corpus du 2026-11-14, `origin/main` = `24e8257832c`).
- **L'organe de qualification** : [rust_crate_qualification.py](../../scripts/notebook_tools/rust_crate_qualification.py) — mesure la distribution, la licence et la maturité d'un projet Rust sans exécuter son code ; réintroduit par la tranche 2 (2026-12-13).
- **Les six licences Franken** : texte intégral lu à la source (`LICENSE` de chaque dépôt, tête épinglée du 13/12) ; copies de travail archivées dans le gisement bibliographique partagé du cluster, hors dépôt (le dépôt est public).
- **Le relevé préliminaire par domaine** : body de l'[Epic #26510](https://github.com/jsboige/CoursIA/issues/26510) (crates.io, docs.rs, dépôts amont, relevé du 14/11).
- **J. Emanuel (Dicklesworthstone)** — [github.com/Dicklesworthstone](https://github.com/Dicklesworthstone) : `franken_numpy`, `frankenscipy`, `franken_networkx` (harnais de conformité différentielle — la forme que doit prendre la garde de parité à trois langues, pli 3).
- **Khaja Hussain**, *What Switching From C# to Rust Actually Taught Me* (dev.to, 2026-07-11) — copie archivée : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Teaching Materials\2026 - Khaja Hussain - What Switching From C# to Rust Actually Taught Me.html`.
- **pyo3#2000** — [github.com/PyO3/pyo3/issues/2000](https://github.com/PyO3/pyo3/issues/2000) (fragilité du pont dans evcxr).

## Ce qui reste (suivi du pli 1, par famille)

Cette première tranche livre le **socle mesuré** (le recensement, ci-dessus) et la **table de correspondance orientée** (crates candidats + verdicts provisoires). Il reste, **famille par famille** et porteur par l'issue du pli 2 :

1. **revérifier chaque crate à la source** — version, date de publication, licence, maturité (production / utilisable / expérimental / abandonné) lues au jour du relevé, pour chaque ligne de la table ; l'organe de qualification le fait désormais pour un projet entier (tranche 2) ;
2. **compléter les verbatims de licence** des crates sous LGPL/MPL/EUPL ou clause additionnelle ;
3. **re tester les ponts** (pyo3 dans evcxr, j4rs) et qualifier le natif `z3` ;
4. **lister les sources consultées par famille** avec URL et date ;
5. **trancher la porte du rider** — obtenir de l'auteur une autorisation écrite nommant les acteurs autorisés et les usages autorisés, ou acter que la qualification documentaire est la seule forme de contribution possible sur les six projets Franken.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
