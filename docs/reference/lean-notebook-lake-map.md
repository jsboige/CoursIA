<!-- fichier généré par scripts/lean/notebook_lake_map.py — ne pas éditer à la main ; relancer le générateur -->

# Quel lake ouvrir pour chaque notebook Lean

Le kernel `lean4-wsl` démarre depuis la racine d'un lake — le dossier qui porte un `lakefile.lean` ou un `lakefile.toml`. Un notebook rangé dans son lake trouve cette racine sans rien faire ; un notebook rangé ailleurs, dans le dossier de sa série, ne la trouve que si on la lui donne : c'est le `<lake>` de `python scripts/notebook_tools/notebook_tools.py execute <notebook.ipynb> --cwd <lake>` ([setup-linux-macos.md](setup-linux-macos.md)). Cette page dit lequel, notebook par notebook. Chaque ligne est mesurée sur les fichiers suivis par git, par `scripts/lean/notebook_lake_map.py` ; aucune n'est une exécution constatée.

Les chemins sont relatifs à `MyIA.AI.Notebooks/`.

## Comment lire la table

Quatre signaux, lus du plus fort au plus faible ; le premier qui parle nomme le lake.

| Signal | Ce qu'il dit | Ce qu'il faut faire |
|---|---|---|
| `ancêtre` | Un lakefile est au-dessus du notebook : le lanceur le trouve seul. | Rien : pas de `--cwd`. |
| `import` | Le notebook importe un module `.lean` d'un lake du dépôt. Entre parenthèses : le nombre de modules importés. | `--cwd <lake>`, et construire ce lake. |
| `nom` | Le nom d'un lake apparaît dans les cellules de code, sans qu'aucun module ne soit importé. | Lire le notebook : le nom cité n'est pas toujours le lake d'exécution. |
| `aucun` | Rien ne rattache le notebook à un lake : il n'importe que des paquets (`Mathlib`), ou rien. | N'importe quel lake convenant (voir sa ligne). |

Kernels déclarés autres que `lean4-wsl` : `lean4`, `lean4-wsl-conway`, `lean4-wsl-fp1010-5595`, `lean4-wsl-groth16200`, `lean4-wsl-linear`, `lean4-wsl-perc`. Seul le kernel nommé exactement `lean4-wsl` est arrêté par `wsl_papermill.py` quand aucun lakefile ne se trouve au-dessus du notebook ; les autres démarrent depuis le dossier d'exécution — celui du notebook, ou celui de `--cwd` — où le wrapper lit le `lean-toolchain` le plus proche et refuse de démarrer s'il n'en trouve aucun. Certains de ces kernels sont propres à une machine ([setup-linux-macos.md](setup-linux-macos.md)).

## Notebooks à kernel Lean rattachés à un lake

Mesure : 83 notebooks suivis déclarent un kernel Lean. 3 sont rangés dans leur lake ; 57 habitent ailleurs et importent les modules d'un lake ; 3 citent le nom d'un lake sans en importer les modules ; 20 n'importent aucun module d'un lake (tableau suivant).

| Notebook | Kernel déclaré | Lake | Signal | Toolchain du lake |
|---|---|---|---|---|
| `GameTheory/Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb` | `lean4-wsl` | `GameTheory/assignment_lean` (1) | `import` | `v4.33.0` |
| `GameTheory/Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb` | `lean4-wsl` | `GameTheory/Dynamics/dynamics_lean` (2) | `import` | `v4.33.0` |
| `GameTheory/Dynamics/Dynamics-05-Agents-Bornes-Lean.ipynb` | `lean4-wsl` | `GameTheory/Dynamics/dynamics_lean` (1) | `import` | `v4.33.0` |
| `GameTheory/GameTheory-04h-Routing-PriceOfAnarchy-Lean.ipynb` | `lean4-wsl` | `GameTheory/game_theory_lean` (1) | `import` | `v4.33.0` |
| `GameTheory/GameTheory-05b-Lean-Minimax-Lean.ipynb` | `lean4-wsl` | `GameTheory/minimax_lean` (3) | `import` | `v4.33.0` |
| `GameTheory/GameTheory-08d-Lean-CGT-Lean.ipynb` | `lean4-wsl` | `GameTheory/conway_cgt_lean` (1) | `import` | `v4.33.0-rc1` |
| `GameTheory/GameTheory-15b-Lean-CooperativeGames-Lean.ipynb` | `lean4-wsl` | `GameTheory/game_theory_lean` | `nom` | `v4.33.0` |
| `GameTheory/MultiAgentRL/MultiAgentRL-02-Lean-Lemons-Certificat-Lean.ipynb` | `lean4-wsl` | `GameTheory/asymmetric_information_lean` (1) | `import` | `v4.35.0` |
| `GameTheory/MultiAgentRL/MultiAgentRL-03-Lean-Screening-Signaling-Lean.ipynb` | `lean4-wsl` | `GameTheory/asymmetric_information_lean` (4) | `import` | `v4.35.0` |
| `GameTheory/SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb` | `lean4-wsl` | `GameTheory/SocialChoice/social_choice_core_lean` | `nom` | `v4.33.0` |
| `IIT/IIT-07-Integration-Par-Coupes-Lean.ipynb` | `lean4-wsl` | `IIT/iit_lean` (1) | `import` | `v4.33.0` |
| `IIT/IIT-08-Parite-De-Bout-En-Bout-Lean.ipynb` | `lean4-wsl` | `IIT/iit_lean` (1) | `import` | `v4.33.0` |
| `IIT/IIT-08b-Parite-et-Broadcast-Lean.ipynb` | `lean4-wsl` | `IIT/iit_lean` (1) | `import` | `v4.33.0` |
| `IIT/IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb` | `lean4-wsl` | `IIT/iit_lean` (1) | `import` | `v4.33.0` |
| `ML/ApprentissageSymbolique/SL-01b-LogicalLearning-Lean.ipynb` | `lean4-wsl` | `ML/learning_theory_lean` (14) | `import` | `v4.33.0` |
| `ML/DataScienceWithAgents/02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb` | `lean4-wsl` | `ML/learning_theory_lean` (6) | `import` | `v4.33.0` |
| `ML/DataScienceWithAgents/02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb` | `lean4-wsl` | `ML/learning_theory_lean` (2) | `import` | `v4.33.0` |
| `ML/DataScienceWithAgents/02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb` | `lean4-wsl` | `ML/learning_theory_lean` (2) | `import` | `v4.33.0` |
| `ML/Vision/CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb` | `lean4-wsl` | `ML/learning_theory_lean` (1) | `import` | `v4.33.0` |
| `Probas/Applications/Percolation/Percolation-02-Lean.ipynb` | `lean4-wsl-perc` | `Probas/Applications/Percolation/percolation_lean` (1) | `import` | `v4.33.0` |
| `Probas/Applications/Percolation/Percolation-04-Sharpness-Lean.ipynb` | `lean4-wsl-perc` | `Probas/Applications/Percolation/percolation_lean` (1) | `import` | `v4.33.0` |
| `Probas/DecisionTheory/DecInfer/DecInfer-01b-ExpectedUtility-Lean.ipynb` | `lean4-wsl` | `Probas/DecisionTheory/decision_theory_lean` (3) | `import` | `v4.33.0` |
| `Probas/DecisionTheory/DecInfer/DecInfer-01c-Coherence-Lean.ipynb` | `lean4-wsl` | `Probas/DecisionTheory/decision_theory_lean` (2) | `import` | `v4.33.0` |
| `Probas/DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb` | `lean4-wsl` | `Probas/DecisionTheory/decision_theory_lean` | `nom` | `v4.33.0` |
| `QuantConnect/kelly_lean/Kelly-00-Companion-Lean.ipynb` | `lean4-wsl` | `QuantConnect/kelly_lean` | `ancêtre` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-05-Pattern-Tour-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Automata/conway_lean` (6) | `import` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-07-Hashlife-Correctness-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Automata/conway_lean` (15) | `import` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-08b-Certificat-Translateur-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Automata/conway_lean` (2) | `import` | `v4.33.0` |
| `SciencesCalcul/Informatique/Compression/Compression-03c-Deflate-zlib-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Compression/Compression_deflate_lean` (1) | `import` | `v4.37.0` |
| `SciencesCalcul/Informatique/Compression/Compression_lean/Compression-01b-Kraft-McMillan-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Compression/Compression_lean` | `ancêtre` | `v4.33.0` |
| `SciencesCalcul/Informatique/Compression/Compression_lean/Compression-06b-MDLKolmogorov-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Compression/Compression_lean` | `ancêtre` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-03-Converse-Native-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` (6) | `import` | `v4.33.0` |
| `SciencesCalcul/Informatique/Verification/VERIF-03-ERC20-Invariant-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/SmartContracts/erc20_lean` (3) | `import` | `v4.33.0` |
| `SciencesCalcul/Informatique/Verification/VERIF-04-Calibration-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/calibration_lean` (3) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb` | `lean4-wsl-linear` | `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` (2) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb` | `lean4-wsl-linear` | `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` (1) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-02b-Matrices-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` (1) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06b-Sensibilite-2026-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/sensitivity_lean` (4) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06b-Sensibilite-2026-Lean_en.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/sensitivity_lean` (4) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-07-Percolation-Critique-Lean.ipynb` | `lean4-wsl` | `Probas/Applications/Percolation/percolation_lean` (5) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-07-Percolation-Critique-Lean_en.ipynb` | `lean4-wsl` | `Probas/Applications/Percolation/percolation_lean` (5) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Galois/galois_lean` (3) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` (2) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-04-Companion-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` (4) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` (4) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07-Capacity-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` (1) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` (5) | `import` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Serre100/SERRE-08-serre-dans-mathlib-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Mathematiques/Serre100/serre100_lean` (1) | `import` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb` | `lean4-wsl-conway` | `SciencesCalcul/Informatique/Automata/conway_lean` (3) | `import` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Automata/conway_lean` (1) | `import` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb` | `lean4-wsl` | `SciencesCalcul/Informatique/Automata/conway_lean` (4) | `import` | `v4.33.0` |
| `Search/Part1-Foundations/Search-09e-Komlos-Lean.ipynb` | `lean4-wsl` | `Search/discrepancy_lean` (27) | `import` | `v4.33.0` |
| `Sudoku/Sudoku-19-Lean-Propagation-Lean.ipynb` | `lean4-wsl` | `Sudoku/sudoku_lean` (7) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-11-TorchLean-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/torchlean_lean` (1) | `import` | `v4.35.0` |
| `SymbolicAI/Lean/Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb` | `lean4-wsl-linear` | `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` (3) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-12b-Sensitivity-Theorem-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/sensitivity_lean` (1) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-12c-Tensor-Product-Representations-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/sensitivity_lean` (1) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-33-Distribution-Spaces-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/calibration_lean` (1) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-36-Structures-Finies-MUH-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/tegmark_muh_lean` (9) | `import` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-44-Trace-Frobenius-1728-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Lean/mathlib_examples` (3) | `import` | `v4.33.0` |
| `SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Planners/planning_lean` (3) | `import` | `v4.33.0` |
| `SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/SmartContracts/erc20_lean` (3) | `import` | `v4.33.0` |
| `SymbolicAI/Tweety/Tweety-05b-Argumentation-Lean.ipynb` | `lean4-wsl` | `SymbolicAI/Tweety/argumentation_lean` (6) | `import` | `v4.33.0` |

## Notebooks à kernel Lean qu'aucun lake ne retient

Ces notebooks n'importent aucun module d'un lake du dépôt. Le lanceur leur demande tout de même une racine de lake : « Lacs candidats » compte les lacs non vendus qui déclarent les paquets importés — à la toolchain de l'ancre quand le notebook en a une au-dessus de lui (le `lean-toolchain` le plus proche). Un compte nul dit qu'aucun lake du dépôt ne fournit ces paquets.

| Notebook | Kernel déclaré | Paquets importés | Ancre de toolchain | Lacs candidats |
|---|---|---|---|---|
| `GameTheory/GameTheory-02b-Lean-Definitions-Lean.ipynb` | `lean4-wsl` | aucun import | aucune | 51 |
| `GameTheory/GameTheory-02f-Lean-Apt-Zvesper-Formalisation-Publiee-Lean.ipynb` | `lean4-wsl-fp1010-5595` | `Papers` | aucune | 0 |
| `GameTheory/GameTheory-04b-Lean-NashExistence-Lean.ipynb` | `lean4-wsl` | aucun import | aucune | 51 |
| `GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb` | `lean4-wsl` | aucun import | aucune | 51 |
| `GameTheory/GameTheory-11b-Lean-BayesianGamesExt-Lean.ipynb` | `lean4-wsl` | aucun import | aucune | 51 |
| `SciencesCalcul/Informatique/Automata/GOL-03-Vie-Lean.ipynb` | `lean4-wsl` | aucun import | aucune | 51 |
| `SciencesCalcul/Informatique/Verification/VERIF-01-Confiance-Preuves-Lean.ipynb` | `lean4-wsl` | `Mathlib` | aucune | 43 |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-03-PFR-Lean.ipynb` | `lean4-wsl` | `Mathlib`, `PFR` | aucune | 0 |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb` | `lean4-wsl` | `Mathlib` | `v4.35.0` (`SciencesCalcul/Mathematiques/Grothendieck/lean-toolchain`) | 3 |
| `SymbolicAI/Lean/Lean-02-Dependent-Types-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-03-Propositions-Proofs-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-04-Quantifiers-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-05-Tactics-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-06-Mathlib-Essentials-Lean.ipynb` | `lean4-wsl` | `Lake`, `Mathlib` | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 3 |
| `SymbolicAI/Lean/Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb` | `lean4-wsl-groth16200` | `Mathlib` | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 3 |
| `SymbolicAI/Lean/Lean-14b-Finiteness-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-16b-Conway-FRACTRAN-Lean.ipynb` | `lean4-wsl` | aucun import | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 7 |
| `SymbolicAI/Lean/Lean-26-Munkres-Tribute-Lean.ipynb` | `lean4-wsl` | `Mathlib` | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 3 |
| `SymbolicAI/Lean/Lean-27-EdgeColoring-Tutte-Lean.ipynb` | `lean4-wsl` | `Mathlib` | `v4.35.0` (`SymbolicAI/Lean/lean-toolchain`) | 3 |
| `docker-configurations/notebook-runner/witness/witness-lean4.ipynb` | `lean4` | aucun import | aucune | 51 |

## Notebooks compagnons qui citent un lake

137 notebooks dont le kernel n'est pas Lean citent, dans leurs cellules de code, le nom d'un lake du dépôt. Ils ne passent pas par la remontée du kernel Lean : leur code désigne lui-même un lake — qu'il faut avoir construit. Celui qui en compare plusieurs en cite plusieurs ; la colonne les donne dans leur ordre d'apparition.

| Notebook | Kernel déclaré | Lake(s) cité(s) dans le code | Toolchain |
|---|---|---|---|
| `GameTheory/Coalitions/Coalitions-03-Echange-de-Reins-Lean-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb` | `python3` | `GameTheory/Dynamics/dynamics_lean` ; `GameTheory/game_theory_lean` ; `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-CSharp.ipynb` | `.net-csharp` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03b-Chambres-Murs-Chemins-Lean-Rust.ipynb` | `rust` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03e-Meta-Actions-Tarifees-CSharp.ipynb` | `.net-csharp` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-03e-Meta-Actions-Tarifees-Rust.ipynb` | `rust` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/GameTheory-06l-Capstone-Dynamics-CSharp.ipynb` | `.net-csharp` | `GameTheory/Dynamics/dynamics_lean` | `v4.33.0` |
| `GameTheory/GameTheory-06l-Capstone-Dynamics-Python.ipynb` | `python3` | `GameTheory/Dynamics/dynamics_lean` | `v4.33.0` |
| `GameTheory/GameTheory-06l-Capstone-Dynamics-Rust.ipynb` | `rust` | `GameTheory/Dynamics/dynamics_lean` | `v4.33.0` |
| `GameTheory/GameTheory-15g-Capstone-Coalitions-CSharp.ipynb` | `.net-csharp` | `GameTheory/assignment_lean` | `v4.33.0` |
| `GameTheory/GameTheory-15g-Capstone-Coalitions-Python.ipynb` | `python3` | `GameTheory/assignment_lean` | `v4.33.0` |
| `GameTheory/GameTheory-15g-Capstone-Coalitions-Rust.ipynb` | `rust` | `GameTheory/assignment_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16b-Automated-Mechanism-Design-CSharp.ipynb` | `.net-csharp` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16b-Automated-Mechanism-Design-Python.ipynb` | `python3` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16b-Automated-Mechanism-Design-Rust.ipynb` | `rust` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16d-LLM-Players-Othman-Sandholm-Python.ipynb` | `python3` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16l-Capstone-Choix-Social-CSharp.ipynb` | `.net-csharp` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16l-Capstone-Choix-Social-Python.ipynb` | `python3` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-16l-Capstone-Choix-Social-Rust.ipynb` | `rust` | `GameTheory/SocialChoice/social_choice_core_lean` | `v4.33.0` |
| `GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/Metajeux/Metajeux-03-Abstraction-a-Dette-CSharp.ipynb` | `.net-csharp` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/Metajeux/Metajeux-03-Abstraction-a-Dette-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/Metajeux/Metajeux-03-Abstraction-a-Dette-Rust.ipynb` | `rust` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/SocialChoice/ChoixSocial-02-Stable-Marriage-Gale-Shapley-CSharp.ipynb` | `.net-csharp` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-CSharp.ipynb` | `.net-csharp` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb` | `python3` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Rust.ipynb` | `rust` | `GameTheory/game_theory_lean` | `v4.33.0` |
| `IIT/ICT-Series/ICT-01-UniverselFragile-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `IIT/ICT-Series/ICT-01-UniverselFragile-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `IIT/ICT-Series/ICT-01-UniverselFragile-Rust.ipynb` | `rust` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `IIT/ICT-Series/ICT-01b-Life-SubstratCertifie-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `IIT/ICT-Series/lentilles/ICT-23-PersonaCatastrophe-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-01-Regles-Vie-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-04-Canons-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Automata/GOL-13-Metamathematique-Empirique-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Complexity/busybeaver_lean` | `v4.35.0` |
| `SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python_en.ipynb` | `python3` | `SciencesCalcul/Informatique/Complexity/busybeaver_lean` | `v4.35.0` |
| `SciencesCalcul/Informatique/Complexity/Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Complexity/covering_lean` | `v4.35.0-rc3` |
| `SciencesCalcul/Informatique/Complexity/Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python_en.ipynb` | `python3` | `SciencesCalcul/Informatique/Complexity/covering_lean` | `v4.35.0-rc3` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Rust.ipynb` | `rust` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-02-Detection-Flips-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Rust.ipynb` | `rust` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb` | `python3` | `SymbolicAI/SmartContracts/erc20_lean` | `v4.33.0` |
| `SciencesCalcul/Informatique/Verification/VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Informatique/Verification/VERIF-07-FairBot-Loeb-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Informatique/Verification/VERIF-09-Compacite-Premier-Ordre-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Verification/compactness_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Analyse/kls_lean` | `v4.32.1` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06-Sensibilite-2026-Lean-CSharp.ipynb` | `.net-csharp` | `SymbolicAI/Lean/sensitivity_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/sensitivity_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python_en.ipynb` | `python3` | `SymbolicAI/Lean/sensitivity_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Rust.ipynb` | `rust` | `SymbolicAI/Lean/sensitivity_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-10-Reflexion-Thurston-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` ; `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` ; `GameTheory/Dynamics/dynamics_lean` ; `Probas/DecisionTheory/decision_theory_lean` ; `SciencesCalcul/Informatique/Automata/conway_lean` ; `SciencesCalcul/Mathematiques/Analyse/kls_lean` | `v4.33.0`, `v4.32.1` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-10-Reflexion-Thurston-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Analyse/kls_lean` ; `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.32.1`, `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` ; `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-12-Comptage-Matching-Lean-CSharp.ipynb` | `.net-csharp` | `GameTheory/assignment_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb` | `python3` | `GameTheory/assignment_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python_en.ipynb` | `python3` | `GameTheory/assignment_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/calibration_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Analyse/ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python_en.ipynb` | `python3` | `SymbolicAI/Lean/calibration_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Galois/GALOIS-00-Groupe-M23-Design-Witt-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Galois/galois_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Galois/galois_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/differential_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/differential_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/GeometrieDifferentielle/GEODIFF-03-Bonnet-Myers-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/differential_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Geometry/Geometry-05b-Largeur-Moyenne-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-Rust.ipynb` | `rust` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07-Capacity-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-07-Capacity-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-09-Sites-Topologies-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-09-Sites-Topologies-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-10-SheavesOnSpaces-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-10-SheavesOnSpaces-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-11-Metamathematique-Empirique-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-11-Metamathematique-Empirique-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-12-CohomologieDesFaisceaux-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-12-CohomologieDesFaisceaux-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-13-Injectifs-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-13-Injectifs-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Grothendieck/GROTH-13-Injectifs-Rust.ipynb` | `rust` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Rust.ipynb` | `rust` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Langlands/LANGLANDS-03-chaine-de-modularite-vers-fermat-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Langlands/LANGLANDS-03-chaine-de-modularite-vers-fermat-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-From-Scratch-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-09-Geometries-Thurston-Orbifoldes-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-09-Geometries-Thurston-Orbifoldes-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Noeuds/KNOTS-10-Monoide-Somme-Connexe-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `v4.33.0` |
| `SciencesCalcul/Mathematiques/Riemann200/14-deux-annonces-grh-meme-jour.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/Riemann200/16-ce-que-lean-enonce-vraiment.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/Riemann200/17-l-autre-hypothese-de-riemann.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Mathematiques/Serre100/SERRE-01-corps-finis-borne-hasse-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SciencesCalcul/Physique/InformationQuantique/InfoQuant-07b-CHSH-Trois-Plafonds-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SciencesCalcul/Physique/InformationQuantique/Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb` | `python3` | `Search/search_lean` ; `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SymbolicAI/Lean/Lean-07b-Examples-Python.ipynb` | `python3-wsl` | `Search/discrepancy_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-11b-TorchLean-Python.ipynb` | `python3` | `SymbolicAI/Lean/torchlean_lean` | `v4.35.0` |
| `SymbolicAI/Lean/Lean-12-Sensitivity-Theorem-Lean-Python.ipynb` | `python3-lean` | `SymbolicAI/Lean/sensitivity_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-14-Finiteness-Derivatives-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/finiteness_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Informatique/Automata/conway_lean` ; `GameTheory/conway_cgt_lean` | `v4.33.0`, `v4.33.0-rc1` |
| `SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/Automata/conway_lean` ; `GameTheory/conway_cgt_lean` | `v4.33.0`, `v4.33.0-rc1` |
| `SymbolicAI/Lean/Lean-16-Conway-Homme-et-Oeuvre-Lean-Rust.ipynb` | `rust` | `SciencesCalcul/Informatique/Automata/conway_lean` ; `GameTheory/conway_cgt_lean` | `v4.33.0`, `v4.33.0-rc1` |
| `SymbolicAI/Lean/Lean-21-Capstone-MIMO-Python.ipynb` | `python3` | `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-29-Capstone-Langlands-CSharp.ipynb` | `.net-csharp` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-29-Capstone-Langlands-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-29-Capstone-Langlands-Rust.ipynb` | `rust` | `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-39-Capstone-GOL-Python.ipynb` | `python3-lean` | `SciencesCalcul/Informatique/Automata/conway_lean` | `v4.33.0` |
| `SymbolicAI/Lean/Lean-42-Poincare-Conjecture-Python.ipynb` | `python3` | `SymbolicAI/Lean/differential_lean` | `v4.33.1` |
| `SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb` | `python3` | `SymbolicAI/SmartContracts/erc20_lean` | `v4.33.0` |
| `SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Rust.ipynb` | `rust` | `SymbolicAI/SmartContracts/erc20_lean` | `v4.33.0` |
| `SymbolicAI/SymPy/SymPy-08-Dialogue-Avec-Lean-Python.ipynb` | `python3` | `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `v4.33.0` |
| `SymbolicAI/Tweety/Tweety-02d-FOL-Lab-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SymbolicAI/Tweety/Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SymbolicAI/Tweety/Tweety-02f-Modal-Zoo-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SymbolicAI/Tweety/Tweety-03b-Modal-Lab-Lean-Python.ipynb` | `python3` | `SymbolicAI/Lean/formal_logic_lean` | `v4.33.1` |
| `SymbolicAI/Tweety/Tweety-05d-Stable-Synthesis-Lean-Python.ipynb` | `python3` | `SymbolicAI/Tweety/argumentation_lean` | `v4.33.0` |

## Ancres de toolchain hors lake

Un `lean-toolchain` suivi qui ne pend à aucun lakefile épingle la toolchain d'une série. Le wrapper du kernel lit la toolchain la plus proche de son dossier d'exécution : celle du lake quand `--cwd` lui en donne un, sinon l'ancre au-dessus du notebook.

| Dossier | Toolchain |
|---|---|
| `SciencesCalcul/Mathematiques/Grothendieck/lean-toolchain` | `v4.35.0` |
| `SymbolicAI/Lean/lean-toolchain` | `v4.35.0` |

## Lakes du dépôt

51 lacs suivis portent un `lakefile.lean` ou un `lakefile.toml` ; 2 lake(s) vendu(s), hors de cette table et de la mesure : `GameTheory/SocialChoice/social_choice_lean_peters`, `SymbolicAI/Lean/agent_tests/prover/session_state/reference_docs/stable_marriage/upstream`. « CI » dit si le lake est déclaré dans `scripts/lean/ci_lakes.json` ; la carte complète des lacs et de leurs modules est dans [lean-material-map.md](lean-material-map.md).

| Lake | Lakefile | Toolchain | Mathlib | CI | Notebooks à kernel Lean | Compagnons |
|---|---|---|---|---|---|---|
| `GameTheory/Dynamics/dynamics_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 5 |
| `GameTheory/SocialChoice/social_choice_core_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 8 |
| `GameTheory/assignment_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 6 |
| `GameTheory/asymmetric_information_lean` | `lakefile.toml` | `v4.35.0` | non | oui | 2 | 0 |
| `GameTheory/conway_cgt_lean` | `lakefile.lean` | `v4.33.0-rc1` | oui | oui | 1 | 3 |
| `GameTheory/game_theory_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 16 |
| `GameTheory/lean_game_defs` | `lakefile.toml` | `v4.35.0` | non | oui | 0 | 0 |
| `GameTheory/lean_game_defs_ext` | `lakefile.toml` | `v4.35.0` | non | oui | 0 | 0 |
| `GameTheory/minimax_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `IIT/iit_lean` | `lakefile.lean` | `v4.33.0` | non | oui | 4 | 0 |
| `ML/learning_theory_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 5 | 0 |
| `Probas/Applications/Percolation/percolation_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 4 | 0 |
| `Probas/DecisionTheory/decision_theory_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 3 | 1 |
| `QuantConnect/kelly_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `SciencesCalcul/Informatique/Automata/conway_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 6 | 20 |
| `SciencesCalcul/Informatique/Complexity/busybeaver_lean` | `lakefile.lean` | `v4.35.0` | oui | oui | 0 | 2 |
| `SciencesCalcul/Informatique/Complexity/covering_lean` | `lakefile.lean` | `v4.35.0-rc3` | oui | oui | 0 | 2 |
| `SciencesCalcul/Informatique/Complexity/nf_bb_lean` | `lakefile.lean` | `v4.35.0` | oui | oui | 0 | 0 |
| `SciencesCalcul/Informatique/Compression/Compression_deflate_lean` | `lakefile.lean` | `v4.37.0` | non | oui | 1 | 0 |
| `SciencesCalcul/Informatique/Compression/Compression_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 0 |
| `SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 8 |
| `SciencesCalcul/Informatique/Verification/compactness_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 1 |
| `SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 4 | 1 |
| `SciencesCalcul/Mathematiques/Analyse/kls_lean` | `lakefile.lean` | `v4.32.1` | oui | oui | 0 | 3 |
| `SciencesCalcul/Mathematiques/Galois/galois_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 2 |
| `SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 5 |
| `SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 2 |
| `SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 5 |
| `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 19 |
| `SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 7 |
| `SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 10 |
| `SciencesCalcul/Mathematiques/Riemann200/riemann200_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 0 |
| `SciencesCalcul/Mathematiques/Serre100/serre100_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `SciencesCalcul/Physique/Chaines/chaines_lean` | `lakefile.lean` | `v4.35.0` | non | oui | 0 | 0 |
| `Search/discrepancy_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 1 |
| `Search/search_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 1 |
| `Sudoku/sudoku_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `SymbolicAI/Lean/calibration_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 2 |
| `SymbolicAI/Lean/combinators_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 0 | 0 |
| `SymbolicAI/Lean/differential_lean` | `lakefile.lean` | `v4.33.1` | oui | oui | 0 | 4 |
| `SymbolicAI/Lean/differential_poincare_lean` | `lakefile.lean` | `v4.33.1` | oui | oui | 0 | 0 |
| `SymbolicAI/Lean/finiteness_lean` | `lakefile.lean` | `v4.33.0` | non | oui | 0 | 1 |
| `SymbolicAI/Lean/formal_logic_lean` | `lakefile.lean` | `v4.33.1` | oui | oui | 0 | 11 |
| `SymbolicAI/Lean/mathlib_examples` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `SymbolicAI/Lean/sensitivity_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 4 | 5 |
| `SymbolicAI/Lean/tegmark_muh_lean` | `lakefile.lean` | `v4.33.0` | non | oui | 1 | 0 |
| `SymbolicAI/Lean/torchlean_lean` | `lakefile.lean` | `v4.35.0` | oui | oui | 1 | 1 |
| `SymbolicAI/Planners/planning_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 0 |
| `SymbolicAI/SmartContracts/erc20_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 2 | 3 |
| `SymbolicAI/Tweety/argumentation_lean` | `lakefile.lean` | `v4.33.0` | oui | oui | 1 | 1 |
| `docs/lean/darksnail/build-evidence-2026-10-31` | `lakefile.toml` | `v4.33.0` | oui | non | 0 | 0 |

## Limites de la mesure

- Le signal `import` lit une ligne `import <Module>` dont le module est un fichier `.lean` suivi d'un lake. Les imports de paquets (`Mathlib`) ne rattachent à aucun lake ; un nom importé par une cellule non Lean peut tomber sur un homonyme.
- Le signal `nom` ne reconnaît que les lacs non vendus dont le nom contient `lean` : un notebook ne peut donc se rattacher à `SymbolicAI/Lean/mathlib_examples`, `docs/lean/darksnail/build-evidence-2026-10-31` que par ses imports.
- La table ne dit ni si un lake est construit (`lake build`, `lake exe cache get`), ni si le binaire REPL de sa toolchain existe : deux conditions d'exécution, mesurées par le lanceur au démarrage du kernel.
- Un lake déplacé ou un notebook renommé change la table au commit qui les déplace : c'est le but. Une ligne recopiée à la main, elle, resterait juste jusqu'au premier merge.

## Regénérer cette page

```bash
python scripts/lean/notebook_lake_map.py --write   # réécrit la page
python scripts/lean/notebook_lake_map.py --check  # 0 si elle est à jour
python scripts/lean/notebook_lake_map.py --json   # la mesure, sans la prose
```
