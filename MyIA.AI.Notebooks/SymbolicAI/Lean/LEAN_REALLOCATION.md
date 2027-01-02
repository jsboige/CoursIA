# Table de réallocation de `SymbolicAI/Lean/` — ancien chemin, destination, motif

Livrable de la PR 1 de [#29533](https://github.com/jsboige/CoursIA/issues/29533) : **la table
complète, sans déplacement**. Aucun carnet n'est déplacé par ce document ; il établit ce que
chaque PR de déplacement aura à exécuter, et dans quel ordre.

Le référentiel du déplacement est [#29529](https://github.com/jsboige/CoursIA/issues/29529)
(rééquilibrage), qui remplace le point 4 de #29008 : *un lac bouge avec sa série*.

## 1. Ce que la table mesure

Deux mesures coexistent dans ce document : celle de la PR 1 (#29563, 2026-11-30), qui a
produit la table, et celle du 2026-12-30, faite sur `origin/main` à `ef495470b7c2` puis
reprise le même jour à `3901e23898` après la fusion de #35433 (tranche Analyse). La
première décrit l'arbre de la PR 1, la seconde l'arbre où les déplacements restants se
feront. Elles sont conservées toutes les deux : la première pour la traçabilité, la seconde
pour la décision.

| Grandeur | PR 1 (2026-11-30) | Mesure du 2026-12-30 |
|---|---:|---:|
| Carnets sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` | 202 | 76 |
| dont carnets à la racine de la série | 61 | 76 |
| Sous-séries encore dans la série | 12 | 0 |
| Lacs Lean de la série | 24 | 11 |
| PRs ouvertes qui touchent un carnet de la série | 18 | 9 |
| Carnets décrits en section 3 | 202 | 217 |

Le chiffre des 202 carnets était celui de la PR 1 : les douze sous-séries sont parties
depuis (section 2), et la racine en compte 76 aujourd'hui — cinq de ses carnets
sont partis, vingt l'ont rejointe.

La racine, seule unité qui reste dans la série, se lit ainsi :

| Classe | PR 1 (racine) | Mesure du 2026-12-30 |
|---|---:|---:|
| « outil » (restent en place) | 15 | 21 |
| « sujet » (destination hors `Lean/`) | 38 | 48 |
| « ambigu » (arbitrés un à un) | 3 | 7 |
| Total | 56 | 76 |

Les cinq carnets que la PR 1 décrivait à la racine et qui l'ont quittée depuis (section 3) ne
sont pas comptés dans la colonne « PR 1 (racine) » : cette colonne ne compte que les
56 carnets qui y sont encore.

**Ce qui manque encore, et qui est dit ici plutôt que laissé dans l'ombre** : la
sous-série `Analyse` portait 50 carnets, dont 20 n'ont pas de ligne de table. La tranche
#35433 (2026-12-30) a déplacé la sous-série vers
`MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` sans compléter ces lignes ; la
section 3 garde la mesure de la PR 1 pour les 30 carnets qu'elle décrit et ajoute la traçabilité des vingt autres.

Les commandes qui produisent chaque colonne sont en fin de document (section 8).

**Correction du 2026-12-26** (décision `myia-ai-01` sur #29533, points 1a et 2a) : la sous-série
`VERIF` part **entière** vers `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/`, noms
de fichiers inchangés. Deux carnets classés « outil » (`VERIF-01`, `VERIF-04`) suivent donc la
sous-série et ne restent plus en place : 16 carnets « outil » restent dans `SymbolicAI/Lean/`
(chiffre porté dans le tableau ci-dessus, qui garde la mesure de la PR 1 pour les 202 carnets).
Les lacs `formal_logic_lean`, `erc20_lean` et `calibration_lean` ne bougent pas de leur côté.

## 2. L'ordre des fournées

L'ordre va de la sous-série **la moins occupée en PRs ouvertes** à la plus occupée : chaque
fournée est une PR par sous-série, qui déplace les carnets, déplace le lac avec eux, et
réécrit les références de CI dans la même PR.

Les destinations sont écrites à leur **état final**, pas à leur emplacement actuel : la
décision du mainteneur du 30/11 (transmise par `myia-ai-01`, [commentaire sur #28958]
(https://github.com/jsboige/CoursIA/issues/28958)) renomme la série `InformationCalcul` en
`Informatique/` lors de son passage sous le hub, et `Physique` passe sous
`SciencesCalcul/Physique/`. Les tranches de déplacement du hub suivent l'ordre **Physique**,
puis **Biologie**, puis **Informatique**.

Conséquence pour les fournées de ce tableau : toute fournée dont la destination est sous
`SciencesCalcul/` attend la fusion de la tranche du hub qui porte ce chemin — les deux gestes
déplaceraient la même arborescence. Les destinations sous `Probas/`, `Search/`,
`GameTheory/`, `IIT/` et `SymbolicAI/SmartContracts/` n'ont pas cette contrainte.

| # | Sous-série | Carnets | PRs ouvertes qui bloquent | Lac(s) | Destination | État au 2026-12-30 |
|---|---|---:|---|---|---|---|
| 1 | `Analyse` | 50 | — | `kls_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | **livrée** (#35433, 2026-12-30) — 50 carnets renommés avec le lac `kls_lean` et `ruzsa.py` |
| 2 | `(racine)` | 76 | #35402, #35432, #35599, #35645, #35766, #35848, #35863, #35931, #35956 | — (le lac `busybeaver_lean` a quitté la racine le 2026-12-12, #31289) | `MyIA.AI.Notebooks/IIT/ICT-Series/`, `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/`, `MyIA.AI.Notebooks/Probas/Fondations/`, `MyIA.AI.Notebooks/Probas/Infer/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/`, `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/`, `MyIA.AI.Notebooks/Search/Part1-Foundations/`, `MyIA.AI.Notebooks/Search/Part5-Frontieres/` | **à déplacer** — table complète (section 3) |

Les douze fournées sont livrées ; chacune a son PR, et la section 3 de la
sous-série porte le rappel.

| Sous-série | PR | Date | Fichiers `.ipynb` renommés | Destination atteinte |
|---|---|---|---:|---|
| `Geometry` | #30518 | 2026-12-06 | 11 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` |
| `LINEAR` | #30452 | 2026-12-08 | 2 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` |
| `Galois` | #32395 | 2026-12-16 | 5 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` |
| `Riemann200` | #33124 | 2026-12-20 | 18 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` |
| `Langlands` | #32423 | 2026-12-21 | 7 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` |
| `Serre100` | #33135 | 2026-12-25 | 35 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` |
| `Noeuds` | #32517 | 2026-12-26 | 13 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` |
| `Grothendieck` | #34659 | 2026-12-26 | 20 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` |
| `MIMO` | #32401 | 2026-12-28 | 6 | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` |
| `JeuDeLaVie` | #35293 | 2026-12-29 | 13 | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` |
| `VERIF` | #35335 | 2026-12-29 | 11 | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` |
| `Analyse` | #35433 | 2026-12-30 | 50 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` |

**Ce qui bloque le premier déplacement de la racine** :
`MyIA.AI.Notebooks/SymbolicAI/Lean/README.md` cite les 76 carnets de la racine, et il est touché par neuf
PRs ouvertes (#35599, #35645, #35766, #35848, #35863, #35917, #35924, #35931, #35956). Les carnets eux-mêmes
ne sont occupés que par neuf PRs (#35402, #35432, #35599, #35645, #35766, #35848, #35863, #35931, #35956), qui
portent chacune un à quatre carnets : un déplacement depuis la racine réécrit le README,
et le README se libère quand ces PRs sont fusionnées.

Six de ces PRs ajoutent en outre un carnet à la racine (#35766 `Lean-10` Rust, #35599
`Lean-19` Rust, #35645 `Lean-20` Rust, #35848 `Lean-13e` C#, #35863 `Lean-13` C#, #35956
`Lean-08d`) : ces six fichiers n'existent pas encore sur `main`, la racine en comptera 82
après leur fusion, et ils devront alors recevoir une ligne de table.

## 3. La table complète

Colonnes : **carnet** (chemin actuel sous `Lean/`) · **classe** · **destination** · **motif** ·
**lac** (nom du lac cherché dans le corps du carnet ; `(dir.)` = lac de la sous-série
quand le carnet n'en cite aucun) · **liens entrants** (fichiers de `main` qui citent le carnet,
hors catalogue généré et hors `docs/`) ·
**PRs ouvertes qui bloquent**.

### `Analyse` — 30 carnets décrits (50 dans le dossier), tranche livrée (#35433)

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : La Conjecture de Sendov (preuve L. Mazur, digestion T. Tao, aout 2026) — Digestion… | `kls_lean` (dir.) | 11 | — |
| `Analyse/ANALYSE-02-Tao-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Le manuel Analysis I de T. Tao en Lean 4 (lac `teorth/analysis`) | `kls_lean` (dir.) | 16 | — |
| `Analyse/ANALYSE-02b-Entropie-Shannon-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : L'entropie de Shannon — la marche avant ANALYSE-03 | `kls_lean` (dir.) | 5 | #28352 |
| `Analyse/ANALYSE-02b-Entropie-Shannon-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : L'entropie de Shannon — la marche avant ANALYSE-03 | `kls_lean` (dir.) | 6 | — |
| `Analyse/ANALYSE-02b-Entropie-Shannon-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : L'entropie de Shannon — la marche avant ANALYSE-03 | `kls_lean` (dir.) | 5 | — |
| `Analyse/ANALYSE-03-PFR-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : La conjecture de Freiman-Ruzsa polynomiale (PFR) — Digestion pédagogique | `kls_lean` (dir.) | 20 | — |
| `Analyse/ANALYSE-04-PFR-Primitives-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Trois primitives de PFR, et l'endroit exact où elles cessent de valoir | `kls_lean` (dir.) | 4 | — |
| `Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Trois primitives de PFR, et l'endroit exact où elles cessent de valoir | `kls_lean` (dir.) | 21 | — |
| `Analyse/ANALYSE-04-PFR-Primitives-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Trois primitives de PFR, et l'endroit exact où elles cessent de valoir | `kls_lean` (dir.) | 6 | — |
| `Analyse/ANALYSE-05-KLS-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : La conjecture KLS démontrée — digérer Bizeul–Klartag–Lehec, du socle Lean aux expériences | `geometry_lean, kls_lean, knot_lean, sensitivity_lean` | 16 | — |
| `Analyse/ANALYSE-05b-KLS-Song-Zhang-O1-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Le KLS constant est-il O(1) ? Le passage de `log` a une constante | `kls_lean` | 7 | — |
| `Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Sensibilité 2026 — Huang, le décideur qui réfute, et ce que le dépôt openai/math a bougé | `sensitivity_lean` | 14 | — |
| `Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Sensitivity 2026 — Huang, the refuting decider, and what the openai/math repository moved | `sensitivity_lean` | 5 | — |
| `Analyse/ANALYSE-06b-Sensibilite-2026-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Sensibilité 2026 : notre lac face aux familles d'openai/math (companion natif) | `sensitivity_lean` | 14 | — |
| `Analyse/ANALYSE-06b-Sensibilite-2026-Lean_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Sensitivity 2026: our lake facing the openai/math families (native companion) | `sensitivity_lean` | 5 | — |
| `Analyse/ANALYSE-07-Percolation-Critique-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Applications/Percolation/` | la percolation critique devient mesurable ; sujet : Percolation critique et Ising sur l'arbre (companion natif) | `kls_lean` (dir.) | 17 | — |
| `Analyse/ANALYSE-07-Percolation-Critique-Lean_en.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Applications/Percolation/` | la percolation critique devient mesurable ; sujet : Critical percolation and Ising on the tree (native companion) | `kls_lean` (dir.) | 7 | — |
| `Analyse/ANALYSE-08-Ramsey-VdW-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Ramsey et van der Waerden — l'énumération qui prouve, et le mur où elle s'arrête | `kls_lean` (dir.) | 4 | — |
| `Analyse/ANALYSE-08-Ramsey-VdW-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Ramsey et van der Waerden — l'énumération qui prouve, et le mur où elle s'arrête | `kls_lean` (dir.) | 6 | — |
| `Analyse/ANALYSE-08-Ramsey-VdW-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Ramsey et van der Waerden — l'énumération qui prouve, et le mur où elle s'arrête | `kls_lean` (dir.) | 17 | — |
| `Analyse/ANALYSE-09-Tuilage-Aperiodique-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Un carreau de ℤ³ qui pave sans périodicité totale | `kls_lean` (dir.) | 4 | — |
| `Analyse/ANALYSE-09-Tuilage-Aperiodique-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Un carreau de ℤ³ qui pave sans périodicité totale | `kls_lean` (dir.) | 14 | — |
| `Analyse/ANALYSE-09-Tuilage-Aperiodique-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : A single tile of Z^3 that tiles without full periodicity | `kls_lean` (dir.) | 9 | — |
| `Analyse/ANALYSE-10-Reflexion-Thurston-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Reflexion sur la these de W. P. Thurston — ce que ce depot en fait | `conway_lean, kls_lean, knot_lean` | 10 | — |
| `Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Synthese transverse des pilotes de digestion | `conway_lean, grothendieck_lean, knot_lean` | 9 | — |
| `Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Compter les couplages parfaits — le permanent comme pont, Lean d'un côté, énumération de… | `kls_lean` (dir.) | 20 | — |
| `Analyse/ANALYSE-12-Comptage-Matching-Lean-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Counting perfect matchings — the permanent as a bridge, Lean on one side, enumeration on… | `kls_lean` (dir.) | 6 | — |
| `Analyse/ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Lissage local de Sogge et Kakeya (openai/math, famille 079) | `calibration_lean` | 9 | — |
| `Analyse/ANALYSE-13-Smoothing-Local-Kakeya-Lean-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Sogge local smoothing and Kakeya (openai/math, family 079) | `calibration_lean` | 6 | — |
| `Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/` | l'écoulement devient simulable et vérifiable ; sujet : Euler et Navier–Stokes — reproduction pinée, chaînes de preuve classées, chronologie et… | `kls_lean` (dir.) | 6 | — |

> Etat mesure au 2026-12-30 : la tranche Analyse est livree (#35433, 2026-12-30). Le dossier `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/` n'existe plus : ses 50 carnets ont ete renommes vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` avec le lac `kls_lean` et `ruzsa.py`. La colonne Destination garde la repartition proposee par la PR 1 ; la tranche a range les 50 carnets sous ce seul dossier, qui en porte 51 avec `ANALYSE-19`, deja sur place. `ANALYSE-11`, classe « outil » dans la table, a suivi la sous-serie. La table garde la mesure de la PR 1 ; le complément ci-dessous identifie les vingt autres carnets déplacés.
>
> Les vingt carnets absents de la table initiale sont identifiés ci-dessous par leur chemin et leur destination effectivement livrée. Les colonnes historiques de classification, de liens et de PRs ne sont pas reconstituées a posteriori.

#### Complément de traçabilité : vingt carnets déplacés

Les chemins suivants sont relatifs à `MyIA.AI.Notebooks/` : le préfixe source est `SymbolicAI/Lean/Analyse/` et le préfixe destination est `SciencesCalcul/Mathematiques/Analyse/`. La fusion #35433 (`086380f640c`) conserve chaque nom ci-dessous.

| Nom sous les deux préfixes |
|---|
| `ANALYSE-06-Sensibilite-2026-Lean-CSharp.ipynb` |
| `ANALYSE-06-Sensibilite-2026-Lean-Rust.ipynb` |
| `ANALYSE-09-Tuilage-Aperiodique-Rust.ipynb` |
| `ANALYSE-10-Reflexion-Thurston-CSharp.ipynb` |
| `ANALYSE-12-Comptage-Matching-Lean-CSharp.ipynb` |
| `ANALYSE-14-Euler-Navier-Stokes-Rust.ipynb` |
| `ANALYSE-14b-Lire-Ecoulement-CSharp.ipynb` |
| `ANALYSE-14b-Lire-Ecoulement-Python.ipynb` |
| `ANALYSE-14c-Certificats-Chaine-Euler-Python.ipynb` |
| `ANALYSE-14d-Chronologie-Navier-Stokes-CSharp.ipynb` |
| `ANALYSE-14d-Chronologie-Navier-Stokes-Python.ipynb` |
| `ANALYSE-15-Pisot-Substitution-Conjecture-Python.ipynb` |
| `ANALYSE-15-Pisot-Substitution-Conjecture-Rust.ipynb` |
| `ANALYSE-16-Krzyz-Coefficient-Conjecture-Python.ipynb` |
| `ANALYSE-16-Krzyz-Coefficient-Conjecture-Rust.ipynb` |
| `ANALYSE-17-Digestion-Preuve-Generee-IA-Sous-Espace-Invariant-Python.ipynb` |
| `ANALYSE-17-Digestion-Preuve-Generee-IA-Sous-Espace-Invariant-Rust.ipynb` |
| `ANALYSE-18-PaperLib-Schwarz-Domain-Decomposition-Lean-Python.ipynb` |
| `ANALYSE-18-PaperLib-Schwarz-Domain-Decomposition-Lean-Rust.ipynb` |
| `ANALYSE-20-Novikov-Conjecture-Python.ipynb` |

### `Galois` — 2 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` | le groupe de Galois devient calculable ; sujet : le lake `galois_lean` par ses énoncés — compagnon formel natif | `galois_lean` | 1 | — |
| `Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` | le groupe de Galois devient calculable ; sujet : Le problème inverse de Galois — M₂₃ refermé le 9 août 2026 | `galois_lean, grothendieck_lean` | 18 | #29192 |

> Etat mesure au 2026-12-30 : la tranche Galois est livree (#32395, 2026-12-16). La PR a renomme les carnets `.ipynb` et le lac `galois_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `Grothendieck` — 9 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : théorie des catégories en Mathlib — la marche manquante | `grothendieck_lean` | 8 | — |
| `Grothendieck/GROTH-02-Tribut-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Hommage a Alexandre Grothendieck -- Le langage grothendieckien dans Mathlib 4 | `conway_lean, grothendieck_lean, knot_lean` | 19 | #29192 |
| `Grothendieck/GROTH-03-Atelier-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Grothendieck en Lean -- Atelier pratique | `conway_lean, grothendieck_lean, knot_lean` | 13 | #29192 |
| `Grothendieck/GROTH-04-Companion-Lean.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : le lake Grothendieck par ses énoncés (companion formel natif) | `grothendieck_lean` | 15 | — |
| `Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : séries formelles multivariées en Mathlib — la marche manquante | `formal_groups_lean` | 6 | — |
| `Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : croissance des algèbres et dimension de Gelfand–Kirillov | `formal_groups_lean` | 6 | — |
| `Grothendieck/GROTH-06-FormalGroups-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : groupes formels multivariés — compagnon natif | `formal_groups_lean` | 10 | — |
| `Grothendieck/GROTH-07-Capacity-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : les bornes de croissance — compagnon natif | `gkdim_lean` | 3 | — |
| `Grothendieck/GROTH-07-Capacity-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : la capacité — le cœur de la preuve formelle du trou de Smoktunowicz | `gkdim_lean` | 3 | — |

> Etat mesure au 2026-12-30 : la tranche Grothendieck est livree (#34659, 2026-12-26). La PR a renomme les carnets `.ipynb` et les trois lacs `formal_groups_lean`, `gkdim_lean` et `grothendieck_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `Langlands` — 7 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : formes modulaires — de SL₂(ℤ) aux opérateurs de Hecke | `hecke_lean` | 11 | — |
| `Langlands/LANGLANDS-02-monstrous-moonshine-invariant-j-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Monstrous Moonshine : l'invariant $j$ et le monstre | `hecke_lean` (dir.) | 12 | — |
| `Langlands/LANGLANDS-03-chaine-de-modularite-vers-fermat-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : la chaîne de modularité — de l'équation de Fermat à Wiles | `hecke_lean` | 7 | — |
| `Langlands/LANGLANDS-04-umbral-moonshine-reseaux-niemeier-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Umbral Moonshine : les 24 réseaux de Niemeier et le parapluie | `hecke_lean` | 6 | — |
| `Langlands/LANGLANDS-05-szpiro-pasten-2026-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Szpiro : Pasten 2026 rend `N log log N` inconditionnel | `hecke_lean` | 12 | — |
| `Langlands/06-operateurs-de-hecke-natif.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : les opérateurs de Hecke $T_p$ et $U_p$ — compagnon natif du lake `hecke_lean` | `hecke_lean, mimo_lean, sensitivity_lean` | 15 | #29192 |
| `Langlands/LANGLANDS-07-chabauty-kim-iwasawa-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Chabauty–Kim : l'inégalité dimensionnelle par Iwasawa non commutative | `hecke_lean` (dir.) | 2 | — |

> Etat mesure au 2026-12-30 : la tranche Langlands est livree (#32423, 2026-12-21). La PR a renomme les carnets `.ipynb` et le lac `hecke_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `MIMO` — 4 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `MIMO/MIMO-01-Descente-Budget-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Le budget de descente - quand la decroissance borne le nombre de flips | `mimo_lean` | 13 | #29192 |
| `MIMO/MIMO-02-Detection-Flips-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par flips -- le seuil 2 log N sous preuve Lean | `mimo_lean` | 11 | — |
| `MIMO/MIMO-03-Converse-Native-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : le lake `mimo_lean` par ses énoncés — compagnon formel natif | `mimo_lean` | 11 | — |
| `MIMO/MIMO-04-Capstone-Digestion-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Capstone — digérer la détection MIMO par flips | `mimo_lean` | 8 | — |

> Etat mesure au 2026-12-30 : la tranche MIMO est livree (#32401, 2026-12-28). La PR a renomme les carnets `.ipynb` et le lac `mimo_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `Riemann200` — 16 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Riemann200/01-zeta-1859.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Le mémoire de 1859 : zêta et l'hypothèse — quatre pages qui comptent les premiers | `differential_lean, riemann200_lean` | 8 | — |
| `Riemann200/02-formule-explicite.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : La formule explicite : les zéros font la musique des premiers | `differential_lean, riemann200_lean` | 7 | — |
| `Riemann200/03-series-rearrangement.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Séries de Riemann et réarrangement — faire dire n'importe quoi à ln 2 | `differential_lean, riemann200_lean` | 8 | — |
| `Riemann200/04-integrale-riemann.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : L'intégrale de Riemann — les sommes de Darboux, et ce qu'elles mesurent vraiment | `conway_lean, riemann200_lean` | 8 | — |
| `Riemann200/05-sphere-mobius.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : La sphère de Riemann et les transformations de Möbius — un point à l'infini pour voir… | `conway_lean, riemann200_lean` | 6 | — |
| `Riemann200/06-surface-riemann.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Surfaces de Riemann : `sqrt` et `log` enfin univaluées — la monodromie rendue visible | `conway_lean, riemann200_lean` | 6 | — |
| `Riemann200/07-geometrie-riemannienne.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Géométrie riemannienne — l'habilitation de 1854 : métrique, distance, courbure | `riemann200_lean` | 7 | — |
| `Riemann200/08-riemann-mapping.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Cartes conformes et théorème de représentation de Riemann — le disque universel | `conway_lean, riemann200_lean` | 9 | — |
| `Riemann200/09-riemann-lebesgue-fourier.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Riemann–Lebesgue et Fourier — le phénomène de Gibbs mesuré | `riemann200_lean` | 8 | — |
| `Riemann200/10-ondes-riemann.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Le mémoire de 1860 — invariants de Riemann et la naissance des ondes de choc | `riemann200_lean` | 5 | — |
| `Riemann200/11-riemann-roch.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Le théorème de Riemann–Roch — compter les fonctions d'une courbe | `riemann200_lean` | 7 | — |
| `Riemann200/12-zeros-simples-ligne-critique.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Deux tiers des zéros de zêta simples et sur la ligne critique | `riemann200_lean` | 9 | — |
| `Riemann200/12b-grh-ce-quon-peut-calculer.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : GRH : ce qu'on peut calculer — les briques vérifiables d'une annonce | `riemann200_lean` | 3 | — |
| `Riemann200/13-bernoulli-zeta-negatifs-todd.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Bernoulli, valeurs de zêta aux négatifs et Todd genus arithmétique | `formal_logic_lean, riemann200_lean` | 7 | — |
| `Riemann200/14-deux-annonces-grh-meme-jour.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : Deux annonces de GRH le même jour — lire une annonce, pas une preuve | `riemann200_lean` (dir.) | 5 | #29536 |
| `Riemann200/15-espace-tangent-par-les-courbes.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` | Lean digère un résultat d'analyse réelle ; sujet : L'espace tangent par les courbes — les vecteurs que le mémoire n'avait pas nommés | `riemann200_lean` | 3 | — |

> Etat mesure au 2026-12-30 : la tranche Riemann200 est livree (#33124, 2026-12-20). La PR a renomme les carnets `.ipynb` et le lac `riemann200_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `VERIF` — 7 carnets

**Correction du 2026-12-26** (décision `myia-ai-01` sur #29533, points 1a et 2a) : la sous-série
part **entière** vers `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/`, noms de
fichiers inchangés — `VERIF-01`, `VERIF-01b`, `VERIF-01c` et `VERIF-04`, classés « outil »,
suivent la sous-série (le chemin de lecture VERIF-02 → 03 → 01 le demande). Les lacs
`formal_logic_lean`, `erc20_lean` et `calibration_lean` restent sous `SymbolicAI/`. La colonne
Destination est celle du déplacement du 26/12 ; les classes et les autres colonnes gardent la
mesure de la PR 1.

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Verif/VERIF-01-Confiance-Preuves-Lean.ipynb` | outil | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | l'outillage suit la sous-série (décision du 26/12) ; sujet : Confiance et preuves — quand un certificat formel trompe | — | 8 | — |
| `Verif/VERIF-02-ERC20-Invariant-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | l'invariant du standard devient prouvable ; sujet : ERC-20 sous Lean 4 — l'invariant de conservation prouvé | — | 13 | — |
| `Verif/VERIF-03-ERC20-Invariant-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | l'invariant du standard devient prouvable ; sujet : ERC-20 natif : l'invariant de conservation évalué sous le kernel Lean | — | 6 | #29192 |
| `Verif/VERIF-04-Calibration-Lean.ipynb` | outil | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | l'outillage suit la sous-série (décision du 26/12) ; sujet : le lake `calibration_lean` par ses énoncés — compagnon formel natif | `calibration_lean, knot_lean` | 10 | — |
| `Verif/VERIF-05-Coherence-et-Temoin-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la cohérence axiomatique devient prouvée ; sujet : Cohérence et témoin : de Finetti construit le livre qui paie, vNM légitime l'affine | — | 7 | — |
| `Verif/VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la limite de calcul devient une borne prouvée ; sujet : Calculabilité et limites : de l'arrêt aux théorèmes de Gödel | `formal_logic_lean` | 7 | — |
| `Verif/VERIF-07-FairBot-Loeb-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la dynamique de jeu devient prouvée ; sujet : FairBot par le théorème de Löb : coopérer parce que la coopération est prouvable | `formal_logic_lean` | 8 | — |

> Etat mesure au 2026-12-30 : la tranche VERIF est livree (#35335, 2026-12-29). La PR a renomme les carnets `.ipynb` et aucun lac (décision du 26/12 : les lacs de la sous-série gardent leur chemin) vers `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `Geometry` — 9 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 01 — De la figure à l'équation | `geometry_lean` | 13 | — |
| `Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 02 — Prouver par l'algèbre | `geometry_lean` | 11 | #29467 |
| `Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 02b — Saturation et Nullstellensatz : l'opération derrière l'astuce | `geometry_lean` (dir.) | 6 | — |
| `Geometry/Geometry-03-Wu-Method-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 03 — La méthode de Wu | `geometry_lean` | 17 | #29192 |
| `Geometry/Geometry-03b-Ritt-Decomposition-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 03b — Décomposition de Ritt et composantes dégénérées | `geometry_lean` | 13 | — |
| `Geometry/Geometry-04-DD-AR-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 04 — Raisonner comme un géomètre (DD + AR) | `geometry_lean` (dir.) | 5 | — |
| `Geometry/Geometry-04-DD-AR-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 04 — Raisonner comme un géomètre (DD + AR) | `geometry_lean` (dir.) | 11 | — |
| `Geometry/Geometry-04b-IMO-AG-30-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 04b — IMO-AG-30 : la revanche de la méthode de Wu | `geometry_lean` (dir.) | 7 | — |
| `Geometry/Geometry-05-Pont-Formel-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Geometry 05 — Prouvé par Gröbner, prouvé par le noyau | `geometry_lean` | 8 | — |

> Etat mesure au 2026-12-30 : la tranche Geometry est livree (#30518, 2026-12-06). La PR a renomme les carnets `.ipynb` et le lac `geometry_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `JeuDeLaVie` — 12 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `JeuDeLaVie/GOL-01-Regles-Vie-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Hommage a John Conway — Game of Life as Computation | `conway_lean` | 21 | — |
| `JeuDeLaVie/GOL-02-Golly-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Conway Game of Life : les 3 piliers, en images (Golly HashLife présenté, non exécuté) | `conway_lean` | 8 | — |
| `JeuDeLaVie/GOL-03-Vie-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Game of Life sur kernel Lean natif | `conway_lean` | 9 | — |
| `JeuDeLaVie/GOL-04-Canons-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Canons : le barreau 2 de l'échelle des témoins Life | `conway_lean` | 9 | — |
| `JeuDeLaVie/GOL-05-Pattern-Tour-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : la tournée des motifs du Jeu de la Vie — compagnon formel natif de… | `conway_lean` | 7 | — |
| `JeuDeLaVie/GOL-06-Translateur-Life-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Synthèse d'un translateur sur grille bornée | `conway_lean` | 7 | — |
| `JeuDeLaVie/GOL-07-Hashlife-Correctness-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : la preuve de correction Hashlife — compagnon natif du lake `conway_lean` | `conway_lean` | 7 | — |
| `JeuDeLaVie/GOL-08-Loi-II-Translateur-Life-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Loi II, seconde jambe : synthétiser un translateur Life | `conway_lean` (dir.) | 12 | — |
| `JeuDeLaVie/GOL-08b-Certificat-Translateur-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : le certificat d'impossibilite du translateur, prouve en Lean | `conway_lean` | 5 | #29192 |
| `JeuDeLaVie/GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Perplexité structurelle Hashlife : instrument, mesure et question de la complexité | `conway_lean` | 10 | — |
| `JeuDeLaVie/GOL-10-Fractran-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : FRACTRAN : calculer avec des fractions | `conway_lean` (dir.) | 5 | — |
| `JeuDeLaVie/GOL-11-Vie-dans-la-vie-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Vie dans la vie — l'émergence mesurée du Jeu de la Vie | `conway_lean` (dir.) | 2 | #29507 |

> Etat mesure au 2026-12-27 (lane myia-po-2026:CoursIA) : la tranche JeuDeLaVie est livree --
> deplacement `git mv` des carnets et du lac `conway_lean` sous
> `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/`, referents et surfaces de CI
> reecrits, baseline `distinct_code_sorry` du lac `conway_lean` inchangee (1 avant, 1 apres,
> `count_code_sorry.py --json`). La PR et sa discussion sont reliees sur #29533.

### `LINEAR` — 2 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `LINEAR/LINEAR-01-Espaces-Vectoriels-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` | l'algèbre linéaire devient calculable ; sujet : Espaces vectoriels et dimension finie : les marches d'Axler face a Mathlib | `linear_lean` | 5 | #29518 |
| `LINEAR/LINEAR-02-Applications-Lineaires-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` | l'algèbre linéaire devient calculable ; sujet : Applications lineaires : noyau, image, theoreme du rang | `linear_lean` | 5 | #29520 |

> Etat mesure au 2026-12-04 (lane `myia-po-2025:CoursIA`) : la tranche LINEAR est livree --
> deplacement `git mv` des carnets et du lac (blobs identiques), referents et surfaces de CI
> reecrits, baseline `distinct_code_sorry` du lac `linear_lean` inchangee (4 avant, 4 apres,
> `count_code_sorry.py --json`). La PR et sa discussion sont reliees sur #29533.

### `Noeuds` — 9 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Conway, les Nœuds et la Preuve de Piccirillo | `conway_lean, knot_lean` | 16 | — |
| `Noeuds/KNOTS-02-Invariants-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Invariants de Nœuds : Calcul et Vérification | `knot_lean` | 18 | — |
| `Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Le lake `knot_lean` par ses déclarations (compagnon formel) | `knot_lean` | 12 | — |
| `Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Géométrie hyperbolique : tétraèdres idéaux, chirurgie de Dehn, rigidité de Mostow | `knot_lean` | 6 | — |
| `Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Dynamique des tresses : action d'Artin, croissance des longueurs, spectre de Perron | `knot_lean` | 4 | #28352 |
| `Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Dynamique des tresses : action d'Artin, croissance des longueurs, spectre de Perron | `knot_lean` | 5 | #29548 |
| `Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Empilements de cercles : Koebe–Andreev–Thurston et le Riemann mapping discret | `knot_lean` (dir.) | 4 | — |
| `Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Empilements de cercles : Koebe–Andreev–Thurston et le Riemann mapping discret | `knot_lean` (dir.) | 7 | #29366 |
| `Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Feuilletages : la classe de Godbillon–Vey, du critère de Frobenius au flot géodésique | `knot_lean` (dir.) | 4 | #29548 |

> Etat mesure au 2026-12-30 : la tranche Noeuds est livree (#32517, 2026-12-26). La PR a renomme les carnets `.ipynb` et le lac `knot_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `Serre100` — 34 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Serre100/SERRE-01-corps-finis-borne-hasse-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Corps finis et la borne de Hasse — distiller un théorème en un calcul | `serre100_lean` (dir.) | 11 | — |
| `Serre100/SERRE-01b-chevalley-warning-divisibilite-solutions-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Chevalley-Warning : quand le nombre de solutions d'une equation mod q est-il multiple de… | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-02-valeurs-zeta-multiples-finies-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : 2. Valeurs zêta multiples finies — l'anneau des adèles du pauvre | `serre100_lean` | 12 | — |
| `Serre100/SERRE-03-cohomologie-cech-espaces-finis-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Cohomologie de Čech calculée — espaces topologiques finis | `grothendieck_lean` | 10 | — |
| `Serre100/SERRE-04-lemme-yoneda-categories-finies-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Lemme de Yoneda calculé — catégories finies | `grothendieck_lean` | 12 | — |
| `Serre100/SERRE-05-table-de-caracteres-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : 5. Tables de caractères — le squelette combinatoire d'un groupe | `serre100_lean` (dir.) | 14 | — |
| `Serre100/SERRE-06-bulles-minkowski-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Les bulles diaboliques de Minkowski — géométrie des nombres calculée | `serre100_lean` (dir.) | 8 | — |
| `Serre100/SERRE-07-zeros-fonctions-l-gaps-gue-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Zéros de fonctions L, gaps et statistique GUE | `serre100_lean` (dir.) | 17 | — |
| `Serre100/SERRE-08-serre-dans-mathlib-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Serre dans Mathlib — tour guidé des cinq monuments | `serre100_lean` | 14 | #29521 |
| `Serre100/SERRE-09-congruences-tau-lacunarite-delta-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : τ de Ramanujan — congruences, borne de Deligne, et la lacunarité qui s'arrête aux portes… | `serre100_lean` | 14 | — |
| `Serre100/SERRE-10-empilements-borne-lp-cohn-elkies-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Empilements de sphères : la borne linéaire de Cohn–Elkies, calculée | `serre100_lean` (dir.) | 10 | — |
| `Serre100/SERRE-11-corps-quadratiques-reciprocite-quadratique-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Corps quadratiques imaginaires, caractères de Legendre et Kronecker | `serre100_lean` (dir.) | 12 | — |
| `Serre100/SERRE-12-formes-quadratiques-binaires-nombre-classes-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Formes quadratiques binaires et nombre de classes | `serre100_lean` (dir.) | 10 | — |
| `Serre100/SERRE-13-jacobi-kronecker-reciprocite-II-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Loi de reciprocité quadratique II : symbole de Jacobi et symbole de Kronecker | `serre100_lean` (dir.) | 10 | — |
| `Serre100/SERRE-14-formes-quadratiques-composition-gauss-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Composition des formes quadratiques binaires et nombre de classes h(D) | `serre100_lean` (dir.) | 11 | — |
| `Serre100/SERRE-15-quatre-carres-lagrange-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Théorème de Lagrange : tout entier est somme de quatre carrés | `serre100_lean` (dir.) | 11 | — |
| `Serre100/SERRE-16-fonctions-l-dirichlet-progression-premiers-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Fonctions L de Dirichlet et théorème des progressions arithmétiques | `serre100_lean` | 10 | #29525 |
| `Serre100/SERRE-17-chebotarev-frobenius-types-cycles-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Chebotarev : le Frobenius, ses cycles et la densité des types de décomposition | `serre100_lean` (dir.) | 10 | — |
| `Serre100/SERRE-18-discriminant-ramification-critere-dedekind-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Discriminant et ramification : le critère de Dedekind | `serre100_lean` (dir.) | 7 | #29553 |
| `Serre100/SERRE-19-arbres-ping-pong-sl2-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Arbres et ping-pong : sous-groupes libres de SL₂(ℤ) | `serre100_lean` | 7 | — |
| `Serre100/SERRE-20-sylow-p-sous-groupes-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Les théorèmes de Sylow, calculés : combien de $p$-sous-groupes un groupe fini cache-t-il ? | `serre100_lean` | 7 | — |
| `Serre100/SERRE-20b-groupes-abeliens-finis-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Les groupes abéliens finis : forme canonique, morphismes et automorphismes | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-20c-cohomologie-groupe-calculee-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Cohomologie de groupe calculée — H¹, H² et extensions centrales | `serre100_lean` (dir.) | 7 | — |
| `Serre100/SERRE-21-operateurs-hecke-formes-modulaires-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : 21 · Les opérateurs de Hecke, calculés | `serre100_lean` | 7 | — |
| `Serre100/SERRE-22-vecteurs-witt-frobenius-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Vecteurs de Witt : l'arithmétique qui relève Frobenius | `serre100_lean` | 6 | — |
| `Serre100/SERRE-23-e8-viazovska-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : E8 et Viazovska : ce que la machine peut vérifier de la preuve 2016 | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-24-hasse-minkowski-principe-local-global-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Hasse-Minkowski : le principe local-global calculé | `serre100_lean` | 6 | — |
| `Serre100/SERRE-25-groupe-galois-calcule-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Le groupe de Galois calculé : l'étau des types de décomposition | `serre100_lean` (dir.) | 8 | — |
| `Serre100/SERRE-26-trois-carres-legendre-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Le théorème des trois carrés de Legendre | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-27-pell-fermat-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Pell-Fermat : l'équation $x^2 - d\,y^2 = 1$, ses fractions continues et son unité… | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-28-inversion-mobius-phi-euler-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Inversion de Möbius et fonction phi d'Euler | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-29-reciprocite-quadratique-legendre-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Réciprocité quadratique et symbole de Legendre | `serre100_lean` (dir.) | 6 | — |
| `Serre100/SERRE-30-fonction-partition-nombres-pentagonaux-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Carnet 30 : la fonction de partition p(n) par le théorème des nombres pentagonaux | `serre100_lean` (dir.) | 5 | — |
| `Serre100/SERRE-31-squelette-soule-sl3-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Le squelette de Soulé : de l'arbre de Farey à SL₃(ℤ) | `hecke_lean, serre100_lean` | 2 | — |

> Etat mesure au 2026-12-30 : la tranche Serre100 est livree (#33135, 2026-12-25). La PR a renomme les carnets `.ipynb` et le lac `serre100_lean` vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/`, et a reecrit les surfaces de CI (matrice Lean, manifeste, naissances, attestations de paires). La table ci-dessus garde la mesure de la PR 1 ; elle est conservee pour la tracabilite.

### `(racine)` — 76 carnets

Table remesurée le 2026-12-30 sur `origin/main` à `ef495470b7c2` : la racine de
`MyIA.AI.Notebooks/SymbolicAI/Lean/` porte 76 carnets, dont 21 « outil »,
48 « sujet » et 7 « ambigu ». Les 20 carnets que la PR 1 ne
décrivait pas ont reçu ici une ligne ; les colonnes *Liens entrants* et *PRs bloquantes*
sont remesurées, les anciennes valeurs dataient de la PR 1. La colonne *PRs bloquantes*
garde cette mesure ; la liste remesurée le même jour à `3901e23898`, après la fusion de
#35433, est celle de la section 2 (`#35540`, citée dans cette colonne, est fusionnée
depuis).

La colonne *Lac* garde la méthode de la PR 1 (nom du lac cherché dans le corps du carnet)
mais ne porte plus la mention `(dir.)`. À la racine, cette mention était un repli : elle
désignait le lac `busybeaver_lean` pour un carnet qui n'en citait aucun. Ce lac a quitté la
racine le 2026-12-12 (#31289), et un carnet qui n'en cite aucun lit donc `—`. Sur les
lignes reprises de la PR 1 : la plupart rendent la même valeur, d'autres ne diffèrent que par la mise
en forme (un accent grave par lac), d'autres lisaient le repli et lisent `—`, et certaines citent
aujourd'hui un lac que leur corps ne citait pas à cette date (`Lean-03`, `Lean-08b`). Les
lacs qui restent sont en section 6.

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Lean-00-Entrer-Par-Le-Jeu-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean-00 — Entrer dans Lean par le jeu : le Natural Number Game | — | 6 | — |
| `Lean-01-Setup-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Installation et configuration de Lean 4 | — | 40 | — |
| `Lean-02-Dependent-Types-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Types Dependants et Calcul des Constructions | — | 15 | — |
| `Lean-03-Propositions-Proofs-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Propositions et Preuves | `sensitivity_lean` | 18 | — |
| `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Formalized Formal Logic : le laboratoire propositionnel (pont Tweety ↔ Lean) | `formal_logic_lean` | 18 | — |
| `Lean-04-Quantifiers-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Quantificateurs et Logique du Premier Ordre | — | 16 | — |
| `Lean-05-Tactics-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Mode Tactique | — | 16 | — |
| `Lean-06-Mathlib-Essentials-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Mathlib4 : La Bibliotheque Mathematique | `conway_lean`, `mathlib_examples` | 29 | — |
| `Lean-07-LLM-Integration-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Integration des LLMs pour l'Assistance aux Preuves | — | 18 | #35432 |
| `Lean-07b-Examples-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Exemples Progressifs et Benchmarks | — | 14 | — |
| `Lean-08-Agentic-Proving-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Agents Autonomes pour Demonstration de Théorèmes | — | 20 | — |
| `Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/Search/Part1-Foundations/` | la conjecture combinatoire devient calculable ; sujet : le programme Erdős et le pattern conjecture-as-sorry | `grothendieck_lean` | 11 | — |
| `Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean 8c : Tau Ceti — feuille de route, noyau et grille de relecture | — | 6 | — |
| `Lean-09-SK-Multi-Agents-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Multi-Agents avec Semantic Kernel | — | 19 | — |
| `Lean-10-LeanDojo-Lean-CSharp.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean 10 : LeanDojo - ML/LLM Theorem Proving (C#) | — | 6 | #35540 |
| `Lean-10-LeanDojo-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : LeanDojo - ML/LLM Theorem Proving | — | 24 | #35766 |
| `Lean-10b-LeanDojo-v2-Pantograph-Lean-CSharp.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean-10b — LeanDojo-v2 : du traçage à la recherche de preuve (Pantograph) | — | 6 | — |
| `Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : LeanDojo-v2 : du tracage a la recherche de preuve (Pantograph) | `conway_lean`, `knot_lean` | 13 | — |
| `Lean-11-TorchLean-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : TorchLean : Réseaux de Neurones Formellement Vérifiés | `torchlean_lean` | 15 | — |
| `Lean-11b-TorchLean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : TorchLean : Implémentation Python des Réseaux Vérifiés | `torchlean_lean` | 13 | — |
| `Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` | l'algèbre linéaire devient calculable ; sujet : Lean-11c : Capstone escalier - l'algebre lineaire d'Axler (sous-serie LINEAR) | `linear_lean` | 10 | — |
| `Lean-12-Sensitivity-Theorem-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/` | la sensibilité devient prouvée ; sujet : Le Théorème de Sensibilité (Huang 2019) | `sensitivity_lean` | 32 | #35402 |
| `Lean-12b-Sensitivity-Theorem-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/` | la sensibilité devient prouvée ; sujet : Théorème de Sensibilité de Huang (companion formel natif) | `sensitivity_lean` | 15 | — |
| `Lean-12c-Tensor-Product-Representations-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Lean-12c : algèbre TPR — binding, unbinding et constituent surgery dans le noyau Lean | `sensitivity_lean` | 12 | — |
| `Lean-13-Kochen-Specker-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Le Théorème de Kochen-Specker (Cabello 18 vecteurs) + Free Will Theorem + Digest CGLMP… | `conway_lean` | 32 | — |
| `Lean-13b-CHSH-Tsirelson-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : la borne de Tsirelson — digestion formelle de la frontière classique/quantique | `conway_lean` | 28 | — |
| `Lean-13c-CHSH-Landau-Saturation-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13c : la saturation de Tsirelson — le témoin de Pauli et le critère de Landau | `conway_lean` | 21 | — |
| `Lean-13d-CHSH-Indeterminisme-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13d : du CHSH au libre arbitre — la route statistique | — | 16 | — |
| `Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13e : Le Théorème du Libre Arbitre (Conway-Kochen) | `conway_lean` | 23 | — |
| `Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13f : Corrélation de Bell du vide — OQP 12 | `conway_lean` | 8 | — |
| `Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13g : CGLMP — les mesures optimales sur états maximalement intriqués (digest OQP 27) | `conway_lean` | 8 | — |
| `Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13h : Maps PPT et la borne 2(d−1) — OQP 38 | `conway_lean` | 8 | — |
| `Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13i : Jeux non locaux — après CHSH, I3322 et le prix de la précision | — | 5 | — |
| `Lean-14-Finiteness-Derivatives-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/` | la finitude des dérivées devient prouvée ; sujet : Dérivées symboliques de Brzozowski : la finitude qui garantit le matching linéaire | `conway_lean`, `finiteness_lean` | 21 | — |
| `Lean-14b-Finiteness-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/` | la finitude des dérivées devient prouvée ; sujet : Finiteness des dérivées de Brzozowski — compagnon kernel Lean | `finiteness_lean` | 10 | — |
| `Lean-15-Lean-Grothendieck-Visuel-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Lean-15 : Grothendieck en images (jumeau C#) | `grothendieck_lean`, `hecke_lean`, `serre100_lean` | 6 | — |
| `Lean-15-Lean-Grothendieck-Visuel-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Grothendieck en images | `grothendieck_lean`, `hecke_lean`, `serre100_lean` | 14 | — |
| `Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Monodromie et groupe fondamental — le plan épointé à l'œuvre | `grothendieck_lean`, `knot_lean` | 8 | — |
| `Lean-16-Conway-Homme-et-Oeuvre-Lean-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Lean-16 - Conway, l'homme et l'oeuvre (jumeau C#) | `conway_lean` | 9 | — |
| `Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Conway, l'homme et l'oeuvre | `conway_lean` | 24 | — |
| `Lean-16-Conway-Homme-et-Oeuvre-Lean-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Lean-16 - Conway, l'homme et l'oeuvre (jumeau Rust) | `conway_lean` | 8 | — |
| `Lean-16b-Conway-FRACTRAN-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : FRACTRAN, la machine universelle de Conway, sur kernel Lean natif | `conway_lean` | 13 | — |
| `Lean-17-Conway-Bridge-to-Knots-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : Lean-17 : le pont Conway — du Game of Life (16) à la théorie des nœuds (version C#) | — | 6 | — |
| `Lean-17-Conway-Bridge-to-Knots-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : le pont Conway — du Game of Life (16) à la théorie des nœuds (KNOTS-01/02/03) | — | 14 | — |
| `Lean-19-Detection-MIMO-Index-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par index de comptage -- banc d'essai Hoeffding | — | 9 | — |
| `Lean-19-Detection-MIMO-Index-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par index de comptage -- banc d'essai Hoeffding | — | 21 | #35599 |
| `Lean-19b-Borne-Chernoff-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Borne de Chernoff pour le BSC -- extension de Lean-19 | `mimo_lean` | 10 | — |
| `Lean-19b-Borne-Chernoff-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Borne de Chernoff pour le BSC -- extension de Lean-19 | `mimo_lean` | 18 | — |
| `Lean-19b-Borne-Chernoff-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19b : Borne de Chernoff pour le BSC -- extension de Lean-19 | `mimo_lean` | 8 | — |
| `Lean-19c-Borne-Bernstein-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (C#) | — | 12 | — |
| `Lean-19c-Borne-Bernstein-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (Python) | — | 13 | — |
| `Lean-19c-Borne-Bernstein-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (Rust) | — | 8 | — |
| `Lean-19d-Inference-Bayesian-Beta-Binomial-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Infer/` | l'inférence bayésienne devient calculable ; sujet : Lean-19d — Inférence bayésienne Beta-Binomial (C#) | — | 9 | — |
| `Lean-19d-Inference-Bayesian-Beta-Binomial-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Infer/` | l'inférence bayésienne devient calculable ; sujet : Lean-19d — Inférence bayésienne Beta-Binomial (Python) | — | 16 | — |
| `Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Capstone — digérer le travail formel de Tao (sous-série ANALYSE) | — | 14 | — |
| `Lean-20-Capstone-Digestions-Tao-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Capstone — digérer le travail formel de Tao (sous-série ANALYSE) | — | 34 | #35645 |
| `Lean-21-Capstone-MIMO-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Capstone — escalier vers la sous-série MIMO (détection par flips, budget de descente et… | `mimo_lean` | 15 | — |
| `Lean-26-Munkres-Tribute-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Hommage à James R. Munkres — le cours 18.901 dans Mathlib 4 | `knot_lean`, `mathlib_examples` | 13 | — |
| `Lean-27-EdgeColoring-Tutte-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/Search/Part5-Frontieres/` | la frontière combinatoire devient calculable ; sujet : coloration d'arêtes et conjecture de Tutte — compagnon formel | — | 8 | — |
| `Lean-28-Complex-Structure-S6-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Le problème de Hopf sur S⁶ — digestion d'une preuve constructive mécanisée | — | 11 | — |
| `Lean-29-Capstone-Langlands-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Capstone Langlands — l'escalier : de la forme calculée au lac qui la démontre | `geometry_lean`, `hecke_lean` | 6 | — |
| `Lean-29-Capstone-Langlands-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Capstone Langlands — l'escalier : de la forme calculée au lac qui la démontre | `geometry_lean`, `hecke_lean` | 15 | — |
| `Lean-29-Capstone-Langlands-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Capstone Langlands — l'escalier : de la forme calculée au lac qui la démontre | `geometry_lean`, `hecke_lean` | 9 | — |
| `Lean-33-Distribution-Spaces-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : espaces de Schwartz — décroissance et régularité | `calibration_lean` | 12 | — |
| `Lean-36-Structures-Finies-MUH-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/` | la structure informationnelle devient prouvée ; sujet : structures mathematiques finies — l'Annexe A de Tegmark en Lean | `tegmark_muh_lean` | 11 | — |
| `Lean-37-Capstone-Serre100-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Capstone — la sous-série « Serre 100 » | `hecke_lean`, `riemann200_lean`, `serre100_lean` | 27 | — |
| `Lean-39-Capstone-GOL-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Capstone — la sous-série « GOL » | `conway_lean` | 16 | — |
| `Lean-42-Poincare-Conjecture-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Lean-42 — La conjecture de Poincaré en Lean : ce que dit l'énoncé, ce que la preuve mobilise | `conway_lean`, `differential_lean`, `grothendieck_lean`, `knot_lean` | 7 | — |
| `Lean-44-Trace-Frobenius-1728-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean-44 — La trace de Frobenius de la courbe `y² = x³ + x`, sur l'objet de Mathlib | `mathlib_examples`, `serre100_lean` | 9 | — |
| `Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb` | ambig | reste en place | la programmation vérifiée n'a pas de série dans l'arbre ; arbitrage proposé : reste en place comme outillage ; sujet : Lean-45 — Spécification exécutable : un interpréteur Python certifié en Lean 4 | — | 5 | — |
| `Lean-46-Conjecture-De-Vaught-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la logique mathématique devient vérifiable ; sujet : Lean-46 — La conjecture de Vaught tombe : ensemble parfait contre cardinal | — | 16 | — |
| `Lean-46-Conjecture-De-Vaught-Rust.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la logique mathématique devient vérifiable ; sujet : Lean-46 — La conjecture de Vaught tombe : ensemble parfait contre cardinal | — | 6 | — |
| `Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Lean-47 — Ultrafiltres : de Tao à Sheydvasser, et ce que Lean en porte déjà | `differential_lean`, `formal_logic_lean`, `knot_lean` | 8 | — |
| `Lean-47-Ultrafiltres-Tao-Sheydvasser-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Lean-47 — Ultrafiltres : de Tao à Sheydvasser, et ce que Lean en porte déjà | `differential_lean`, `formal_logic_lean`, `knot_lean` | 6 | — |
| `Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Lean-48 — MORPH : compiler un proof-sketch vers Lean 4, et le relire sans modèle de langage | — | 5 | — |
| `Lean-49-Compacite-Premier-Ordre-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | la logique mathématique devient vérifiable ; sujet : Lean-49 — La compacité du premier ordre : ce qu'elle voit, et ce qu'elle ne voit pas | `compactness_lean` | 4 | — |

> Etat mesuré au 2026-12-31 (lane myia-po-2024:CoursIA) : les six carnets `Lean-19b` et `Lean-19c` (bornes de Chernoff et de Bernstein, trois kernels chacun) ont quitté la racine — déplacement `git mv` sans renommage, les noms de fichiers sont inchangés, vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` (#36211). La destination de la PR 1 pour ces six lignes, `MyIA.AI.Notebooks/Probas/Fondations/`, est remplacée par la décision du 20/12 (sous-série à nommer : probabilités ou analyse) ; la sous-série nommée est `Analyse`. Aucun lac ne bouge : les six carnets citent `mimo_lean`, dont le tronc est sous `Informatique/InformationTheory/` depuis #32401. La table ci-dessus garde la mesure de la PR 1 ; les six carnets figurent dans la table « Les carnets qui ont quitté la racine depuis la PR 1 », avec leurs liens entrants remesurés.

> Etat mesuré au 2027-01-01 (lane myia-po-2024:CoursIA) : les neuf carnets `Lean-13` à `Lean-13i` (Kochen-Specker, le CHSH en trois volets, le libre arbitre, la corrélation de Bell du vide, CGLMP, les maps PPT, les jeux non locaux) ont quitté la racine — déplacement `git mv` sans renommage, les noms de fichiers sont inchangés, vers `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/`, la destination que la table ci-dessus annonçait déjà (PR 1) : la sous-série InformationQuantique existe déjà et les reçoit. Aucun lac ne bouge : huit de ces neuf carnets dépendent de `conway_lean`, dont le tronc est sous `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/` — sept le nomment dans leur corps, et `Lean-13d` en importe quatre modules (`Conway.CHSH`, `Conway.CHSHFreeWill`, `Conway.CHSHQuantum`, `Conway.FreeWillTheorem`) sans le nommer ; `Lean-13i` n'a recours à aucun lac. La table ci-dessus garde la mesure de la PR 1 ; les neuf carnets figurent dans la table « Les carnets qui ont quitté la racine depuis la PR 1 », avec leurs liens entrants remesurés sur `origin/main` à `84146e77849` par la définition de la colonne : fichiers distincts qui citent le radical du carnet, hors `docs/` et hors catalogue généré. La méthode de comptage des lignes mesurées par les autres lanes n'a pas été retrouvée ; ces neuf valeurs ne se comparent aux leurs qu'avec cette réserve.

#### Les carnets qui ont quitté la racine depuis la PR 1

| Carnet | Chemin actuel | PR du déplacement | Liens entrants |
|---|---|---|---:|
| `Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python.ipynb` | #33834 | 16 |
| `Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python_en.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python_en.ipynb` | #33834 | 7 |
| `Lean-13-Kochen-Specker-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb` | #29533 | 36 |
| `Lean-13b-CHSH-Tsirelson-Lean.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb` | #29533 | 30 |
| `Lean-13c-CHSH-Landau-Saturation-Lean.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb` | #29533 | 21 |
| `Lean-13d-CHSH-Indeterminisme-Lean.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb` | #29533 | 15 |
| `Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | #29533 | 24 |
| `Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb` | #29533 | 7 |
| `Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb` | #29533 | 7 |
| `Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb` | #29533 | 7 |
| `Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb` | #29533 | 5 |
| `Lean-19b-Borne-Chernoff-CSharp.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-CSharp.ipynb` | #36211 | 9 |
| `Lean-19b-Borne-Chernoff-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Python.ipynb` | #36211 | 23 |
| `Lean-19b-Borne-Chernoff-Rust.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Rust.ipynb` | #36211 | 9 |
| `Lean-19c-Borne-Bernstein-CSharp.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-CSharp.ipynb` | #36211 | 11 |
| `Lean-19c-Borne-Bernstein-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Python.ipynb` | #36211 | 16 |
| `Lean-19c-Borne-Bernstein-Rust.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Rust.ipynb` | #36211 | 7 |
| `Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | #29533 | 14 |
| `Lean-20-Capstone-Digestions-Tao-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Python.ipynb` | #29533 | 40 |
| `Lean-20-Capstone-Digestions-Tao-Rust.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Rust.ipynb` | #29533 | 5 |
| `Lean-33-Distribution-Spaces-Lean.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/Lean-33-Distribution-Spaces-Lean.ipynb` | #29533 | 10 |
| `Lean-38-Capstone-Geometry-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb` | #30518 | 22 |
| `Lean-42-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | #31289 | 1 |
| `Lean-42-Independance-Arithmetique-BusyBeaver-Lean-Python_en.ipynb` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python_en.ipynb` | #31289 | 1 |

> Etat mesuré au 2027-01-01 (lane myia-po-2024:CoursIA) : les quatre carnets `Lean-20` (capstone Digestions Tao, trois kernels) et `Lean-33` (espaces de Schwartz, kernel natif) ont quitté la racine — déplacement `git mv` sans renommage, les noms de fichiers sont inchangés, vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` (#29533), la destination que la table de la section 3 annonçait déjà (PR 1). Aucun lac ne bouge : `Lean-33` importe `Calibration.Distribution` du lac `calibration_lean`, qui reste sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` et sert de répertoire d'exécution au carnet. Les liens entrants des quatre lignes sont remesurés sur `origin/main` (`d84b31a80b1`) : fichiers qui citent le nom du carnet, hors `docs/` et hors catalogue généré, le carnet lui-même exclu. La table de la section 3 garde la mesure de la PR 1 pour ces lignes.

Le carnet `Lean-42-Independance-Arithmetique-BusyBeaver-Lean-Python` a aussi été renommé
en `Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python` : le numéro 42 est
libre à la racine, et `Lean-42-Poincare-Conjecture-Python` le prend sans collision.

## 4. Les « ambigu » tranchés un à un

Les sept carnets que #29424 avait classés « ambigu » (capstone, atelier, compagnon formel)
sont arbitrés ici. Chaque arbitrage est écrit.

| Carnet | Arbitrage | Destination | Motif |
|---|---|---|---|
| `Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` | outil | reste en place (arbitrage) ; renommé avec la sous-série par #35433 vers `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | synthèse transverse des pilotes de digestion : c'est l'outillage lui-même, pas un sujet |
| `Grothendieck/GROTH-03-Atelier-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | atelier pratique sur un sujet : il suit le sujet |
| `Grothendieck/GROTH-04-Companion-Lean.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | compagnon formel du lac `formal_groups_lean` : il suit le lac |
| `Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | capstone qui digère le travail formel de Tao : il suit sa série |
| `Lean-20-Capstone-Digestions-Tao-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | capstone qui digère le travail formel de Tao : il suit sa série |
| `Lean-37-Capstone-Serre100-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | capstone de la sous-série Serre 100 : il suit sa série |
| `Verif/VERIF-04-Calibration-Lean.ipynb` | outil | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | calibration de la confiance dans les preuves : outillage du harnais, qui suit la sous-série (décision du 26/12) |

### Les arbitrages du rafraîchissement du 2026-12-30

Les 20 carnets que la PR 1 ne décrivait pas à la racine ont été lus un à un
(cellule d'ouverture de chaque carnet) et classés. Les lignes
ci-dessous sont celles qui demandaient une décision : point d'entrée de la série, harnais
de relecture, compagnon d'un lac, ou sujet sans série d'accueil évidente. Les autres sont
des jumeaux de carnets déjà classés, ou des sujets dont la destination découle de la
famille (quantique, géométrie, théorie des nombres) : leur ligne est dans la table de la
racine.

| Carnet | Classe | Destination | Motif |
|---|---|---|---|
| `Lean-00-Entrer-Par-Le-Jeu-Python.ipynb` | outil | reste en place | point d'entrée de la série : il enseigne Lean par le jeu (Natural Number Game 4), sans prérequis |
| `Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb` | outil | reste en place | feuille de route, noyau et grille de relecture : c'est le harnais de relecture de la série, pas un sujet |
| `Lean-44-Trace-Frobenius-1728-Lean.ipynb` | outil | reste en place | premier consommateur du lac `mathlib_examples`, qui reste à la racine : le carnet reste avec son lac (même arbitrage que `VERIF-04` pour `calibration_lean`) |
| `Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb` | ambig | reste en place (proposition) | la programmation vérifiée n'a pas de série dans l'arbre ; le carnet enseigne une technique Lean (spécifier, puis prouver) — arbitrage à valider avant tout déplacement |
| `Lean-46-Conjecture-De-Vaught-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` (proposition) | la logique mathématique n'a pas de série propre dans l'arbre ; la destination proposée est la série de la vérification, à côté de `VERIF-06` (calculabilité, théorèmes de Gödel) |
| `Lean-46-Conjecture-De-Vaught-Rust.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` (proposition) | jumeau Rust du précédent |
| `Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb` | outil | reste en place | compilateur de proof-sketches vers Lean 4 : c'est de l'outillage de digestion, pas un sujet |
| `Lean-49-Compacite-Premier-Ordre-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` (proposition) | compacité du premier ordre : même famille logique que `Lean-46` ; son lac `compactness_lean` part avec lui |

Les destinations marquées « proposition » sont des propositions de la lane, pas des
décisions : la méthode de l'EPIC (#29556) veut que l'analyse soit validée avant tout
déplacement, et ces lignes sont précisément celles qui demandent un arbitrage de fond. Elles
sont reprises telles quelles dans la PR de déplacement, ou corrigées si l'arbitrage en
dispose autrement.

## 5. Les « outil » qui restent

Le critère est celui de #29424 : le carnet enseigne **Lean lui-même** (installation, types
dépendants, propositions, quantificateurs, tactiques, Mathlib, agents de preuve, harnais de
confiance) ou est le **compagnon d'outillage** de l'un de ces carnets. Ces 21
carnets restent dans `SymbolicAI/Lean/`. Deux carnets classés « outil » (`VERIF-01`,
`VERIF-04`) ne restent plus : ils ont suivi la sous-série `VERIF` vers
`SciencesCalcul/Informatique/Verification/` le 2026-12-29 (#35335, décision du 26/12 sur
#29533, point 2a) ; les lacs ne bougent pas.

- `Lean-00-Entrer-Par-Le-Jeu-Python.ipynb`
- `Lean-01-Setup-Lean-Python.ipynb`
- `Lean-02-Dependent-Types-Lean.ipynb`
- `Lean-03-Propositions-Proofs-Lean.ipynb`
- `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb`
- `Lean-04-Quantifiers-Lean.ipynb`
- `Lean-05-Tactics-Lean.ipynb`
- `Lean-06-Mathlib-Essentials-Lean.ipynb`
- `Lean-07-LLM-Integration-Lean-Python.ipynb`
- `Lean-07b-Examples-Python.ipynb`
- `Lean-08-Agentic-Proving-Python.ipynb`
- `Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb`
- `Lean-09-SK-Multi-Agents-Lean-Python.ipynb`
- `Lean-10-LeanDojo-Lean-CSharp.ipynb`
- `Lean-10-LeanDojo-Lean-Python.ipynb`
- `Lean-10b-LeanDojo-v2-Pantograph-Lean-CSharp.ipynb`
- `Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb`
- `Lean-11-TorchLean-Lean.ipynb`
- `Lean-11b-TorchLean-Python.ipynb`
- `Lean-44-Trace-Frobenius-1728-Lean.ipynb`
- `Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb`

`Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` était classé « outil » dans la
section `Analyse` ; la tranche #35433 l'a renommé avec le reste de la sous-série vers
`MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/`.

Trois carnets sont classés « outil » ici alors que #29424 les comptait parmi les sujets ;
l'écart est assumé et dit :

- `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` : le laboratoire propositionnel est un
  **pont entre deux formalisations** (Tweety ↔ Lean), donc de l'outillage, pas un sujet nouveau ;
- `Lean-11-TorchLean-Lean.ipynb` et `Lean-11b-TorchLean-Python.ipynb` : TorchLean est un **outil**
  Lean — le lac `torchlean_lean` n'est cité par aucune autre série du dépôt — donc pas un sujet
  qui descendrait ailleurs.

Six carnets sont devenus « outil » au rafraîchissement du 2026-12-30 : `Lean-00` (entrée de
la série), `Lean-08c` (harnais de relecture), `Lean-10` C# et `Lean-10b` C# (jumeaux de
carnets déjà classés « outil »), `Lean-44` (compagnon du lac `mathlib_examples`) et `Lean-48`
(compilateur de proof-sketches).

## 6. Les lacs et leurs références de CI

Un lac bouge avec sa série. Pour chaque lac : le chemin actuel mesuré le 2026-12-30, la
destination, l'état, la base `sorry` à conserver, et les fichiers de CI à réécrire **dans la
PR de déplacement**.

| Lac | Chemin actuel | Destination | État | Base `sorry` | `ci_lakes.json` | `lean-ci-matrix.yml` | `lean_births.json` |
|---|---|---|---|---:|---|---|---|
| `busybeaver_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/busybeaver_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/busybeaver_lean` | déplacé (#31289) | 0 | oui | oui | oui |
| `calibration_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/calibration_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/calibration_lean` | reste en place | 0 | oui | oui | oui |
| `combinators_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/combinators_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/combinators_lean` | à déplacer | 0 | oui | oui | oui |
| `compactness_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/compactness_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/compactness_lean` | déplacé (#35917) | 0 | oui | oui | oui |
| `conway_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean` | déplacé (#35293) | 1 | oui | oui | oui |
| `covering_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/covering_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/covering_lean` | déplacé (#33834) | 0 | oui | oui | oui |
| `differential_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/differential_lean` | à déplacer | 0 | oui | oui | oui |
| `differential_poincare_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/differential_poincare_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/differential_poincare_lean` | à déplacer | 0 | oui | oui | oui |
| `finiteness_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/finiteness_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/finiteness_lean` | à déplacer | 0 | oui | oui | oui |
| `formal_groups_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | déplacé (#34659) | 0 | oui | oui | oui |
| `formal_logic_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/formal_logic_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/formal_logic_lean` | reste en place | 0 | oui | oui | oui |
| `galois_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/galois_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/galois_lean` | déplacé (#32395) | 0 | oui | oui | oui |
| `geometry_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/geometry_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/geometry_lean` | déplacé (#30518) | 0 | oui | oui | oui |
| `gkdim_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | déplacé (#34659) | 0 | oui | oui | oui |
| `grothendieck_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | déplacé (#34659) | 0 | oui | oui | oui |
| `hecke_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/hecke_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/hecke_lean` | déplacé (#32423) | 0 | oui | oui | oui |
| `kls_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/kls_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/kls_lean` | déplacé (#35433) | 0 | oui | oui | oui |
| `knot_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/knot_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/knot_lean` | déplacé (#32517) | 8 | oui | oui | oui |
| `linear_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` | déplacé (#30452) | 7 | oui | oui | oui |
| `mathlib_examples` | `MyIA.AI.Notebooks/SymbolicAI/Lean/mathlib_examples` | `MyIA.AI.Notebooks/SymbolicAI/Lean/mathlib_examples` | reste en place | 0 | oui | oui | oui |
| `mimo_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/mimo_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/mimo_lean` | déplacé (#32401) | 0 | oui | oui | oui |
| `riemann200_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/riemann200_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/riemann200_lean` | déplacé (#33124) | 0 | oui | oui | oui |
| `sensitivity_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/sensitivity_lean` | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/sensitivity_lean` | à déplacer | 0 | oui | oui | oui |
| `serre100_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/serre100_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/serre100_lean` | déplacé (#33135) | 0 | oui | oui | oui |
| `tegmark_muh_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/tegmark_muh_lean` | `MyIA.AI.Notebooks/IIT/ICT-Series/tegmark_muh_lean` | à déplacer | 0 | oui | oui | oui |
| `torchlean_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/torchlean_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/torchlean_lean` | reste en place | 0 | oui | oui | oui |

Les 15 lacs déplacés depuis la PR 1 sont à leur destination : leur chemin actuel est
déjà leur destination, et leur ligne n'a plus de réécriture de chemin à faire — seule la
tranche qui les a déplacés a compté.

Deux lacs nouveaux sont apparus dans la série depuis la PR 1 :

- `compactness_lean` — le lac de `Lean-49-Compacite-Premier-Ordre-Python.ipynb` ; il est
  dans `ci_lakes.json` et dans la matrice, mais **pas** dans `lean_births.json` : l'épingle
  de naissance lui manque ;
- `differential_poincare_lean` — le lac de `Lean-42-Poincare-Conjecture-Python.ipynb` ; sa
  jambe de CI est **suspendue** dans `ci_lakes.json` (`ci-leg: suspended-until-cached`,
  suivie par #29465).

Les bases `sorry` se lisent dans `ci_lakes.json` (champ `sorry-baseline`) : elles valent 0
partout sauf `knot_lean` (8), `linear_lean` (7) et `conway_lean` (1). La PR 1 notait 4 pour
`linear_lean` : la PR 1 y notait 4, le manifeste dit 7 — les deux valeurs ne se comparent
pas. Le lac est déjà à sa destination ; la base à conserver est celle de `ci_lakes.json`
aujourd'hui.

**Exception du 2026-12-26** (décision sur #29533, point 2a) : la sous-série `VERIF` est partie
vers `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` sans ses lacs — `formal_logic_lean`,
`erc20_lean` (sous `SymbolicAI/SmartContracts/`) et `calibration_lean` gardent leur chemin,
comme le tableau ci-dessus l'indique.

La note de la PR 1 sur les « trois lacs sans référence CI » (`kls_lean`, `differential_lean`
et `torchlean_lean`) est périmée : les trois sont référencés dans
`scripts/lean/ci_lakes.json` et dans la matrice au 2026-12-30.

### Les autres références à réécrire

Au-delà des trois fichiers ci-dessus, chaque PR de déplacement doit mettre à jour :

- `scripts/notebook_tools/twin_pairs.d/` — les attestations de paires jumelées qui citent les
  carnets de la sous-série déplacée ;
- `scripts/notebook_tools/rust_conformance.d/` — les attestations de conformité Rust ;
- `scripts/lean/lean_births.json` — l'épingle de naissance du lac ;
- `scripts/lean/check_added_axioms_cliquet.py` — le cliquet d'axiomes ajoutées ;
- les bases `sorry` (le champ `sorry-baseline` de `ci_lakes.json`, et la base des jobs
  `lean-build.yml`) ;
- `MyIA.AI.Notebooks/SymbolicAI/Lean/LEAN_INVENTORY.md` — l'inventaire des lacs de la série.

Les attestations **à reprendre** quand une unité de la série bouge, remesurées le
2026-12-30. La tranche #35433 a livré `Analyse` et mis à jour ses entrées ; il reste
celles de la racine :

| Unité | Attestations `twin_pairs.d` | Registre `rust_conformance.d` |
|---|---|---|
| `Analyse` | 14 : `analyse-02b-entropie-shannon`, `analyse-04-pfr-primitives-c`, `analyse-06-sensibilite-2026-lean-c`, `analyse-08-ramsey-vdw-python-c`, `analyse-09-tuilage-aperiodique-python-c`, `analyse-10-reflexion-thurston-c`, `analyse-12-comptage-matching-lean-c`, `analyse-14-euler-navier-stokes`, `analyse-14b-lire-ecoulement-c`, `analyse-14d-chronologie-navier-stokes-c`, `analyse-15-pisot-substitution-conjecture`, `analyse-16-krzyz-coefficient-conjecture`, `analyse-17-digestion-preuve-generee-ia-sous-espace-invariant`, `analyse-18-paperlib-schwarz-domain-decomposition-lean` | 10 : `analyse-02b-entropie-shannon`, `analyse-04-pfr-primitives`, `analyse-06-sensibilite-2026-lean`, `analyse-08-ramsey-vdw`, `analyse-09-tuilage-aperiodique`, `analyse-14-euler-navier-stokes`, `analyse-15-pisot-substitution-conjecture`, `analyse-16-krzyz-coefficient-conjecture`, `analyse-17-digestion-preuve-generee-ia-sous-espace-invariant`, `analyse-18-paperlib-schwarz-domain-decomposition-lean` |
| `(racine)` | 11 : `lean-10-leandojo-lean-c`, `lean-10b-leandojo-v2-pantograph-c`, `lean-15-lean-grothendieck-visuel-c`, `lean-16-conway-homme-et-oeuvre-lean-c`, `lean-17-conway-bridge-to-knots-c`, `lean-19-detection-mimo-index-c`, `lean-19b-borne-chernoff-c`, `lean-19c-bernstein-bound-for-the-bsc`, `lean-19d-inference-bayesian-beta-binomial-c`, `lean-20-capstone-digestions-tao-c`, `lean-29-capstone-langlands-c` | 6 : `lean-16-conway-homme-et-oeuvre-lean`, `lean-19b-borne-chernoff`, `lean-19c-borne-bernstein`, `lean-29-capstone-langlands`, `lean-46-conjecture-de-vaught`, `lean-47-ultrafiltres-tao-sheydvasser` |

Le registre `twin_pairs.d` contient aussi des attestations de carnets qui ne sont plus à
la racine : `lean-38-capstone-geometry-lean-c` (carnet parti avec la tranche Geometry), et
les attestations `knots-*`, `mimo-*` des sous-séries déjà parties. Elles ne sont pas
à reprendre pour la racine.

## 7. Ce que la PR 1 ne fait pas

- elle **ne déplace aucun carnet** et **ne déplace aucun lac** ;
- elle **n'écrit rien** sous `.claude/` ni sous `.github/` (lecture seule de l'inventaire CI) ;
- elle **ne touche pas** `SciencesCalcul/README.md`, qui reste un README de navigation ;
- chaque PR de déplacement suivra : `git mv`, réécriture des liens par organe, lac et
  références de CI dans la même PR, `lake build` du lac déplacé avec attestation, et comptes
  `sorry` avant/après identiques (`count_code_sorry.py --json`, champ `distinct_code_sorry`).

Le rafraîchissement du 2026-12-30 ne déplace pas davantage de carnet : il ne fait que
remesurer la table sur l'arbre courant et compléter les lignes qui manquaient.

## 8. Les commandes qui produisent la table

```bash
# corpus
git ls-tree -r --name-only origin/main -- MyIA.AI.Notebooks/SymbolicAI/Lean/ | grep '\.ipynb$'

# liens entrants : un grep sur les noms de base, hors catalogue généré et hors docs/
git grep -o -F -f <basenames> origin/main -- '*.ipynb' '*.md' '*.qmd' '*.yml' '*.yaml' \
  '*.json' '*.py' '*.lean' '*.cs' '*.toml' '*.tex' '*.sh' '*.ps1'

# PRs ouvertes qui bloquent
gh pr list --state open --limit 400 --json number,files

# référence effective à un lac : le nom du lac cherché dans le corps du carnet
git show origin/main:<chemin du carnet> | grep -o '<nom du lac>'

# CI : manifeste, matrice, naissances
git show origin/main:scripts/lean/ci_lakes.json
git show origin/main:.github/workflows/lean-ci-matrix.yml
git show origin/main:scripts/lean/lean_births.json
```

Le rafraîchissement du 2026-12-30 a remesuré les colonnes sur `origin/main` à
`ef495470b7c2` : la table datait de la PR 1, et onze des douze sous-séries étaient parties
depuis. La même mesure, reprise le 2026-12-30 à `3901e23898` après la fusion de #35433,
compte les douze sous-séries parties : la série ne porte plus que la racine.
