# Table de réallocation de `SymbolicAI/Lean/` — ancien chemin, destination, motif

Livrable de la PR 1 de [#29533](https://github.com/jsboige/CoursIA/issues/29533) : **la table
complète, sans déplacement**. Aucun carnet n'est déplacé par ce document ; il établit ce que
chaque PR de déplacement aura à exécuter, et dans quel ordre.

Le référentiel du déplacement est [#29529](https://github.com/jsboige/CoursIA/issues/29529)
(rééquilibrage), qui remplace le point 4 de #29008 : *un lac bouge avec sa série*.

## 1. Ce que la table mesure

| Grandeur | Valeur |
|---|---|
| Carnets sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` sur `origin/main` | 202 |
| Sous-séries mesurées | 13 |
| Lacs Lean dans l'arbre | 24 |
| PRs ouvertes qui bloquent au moins un carnet de la série | 18 |
| Carnets classés « outil » (restent en place) | 16 |
| Carnets classés « sujet » (destination hors `Lean/`) | 179 |
| Carnets « ambigu » (arbitrés un à un) | 5 |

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

| # | Sous-série | Carnets | PRs ouvertes qui bloquent | Lac(s) | Destination |
|---|---|---:|---|---|---|
| 1 | `Analyse` | 30 | #28352 | `kls_lean` | `MyIA.AI.Notebooks/Probas/Applications/Percolation/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/`, `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/` |
| 2 | `Galois` | 2 | #29192 | `galois_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` |
| 3 | `Grothendieck` | 9 | #29192 | `formal_groups_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` |
| 4 | `Langlands` | 7 | #29192 | `hecke_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` |
| 5 | `MIMO` | 4 | #29192 | — | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` |
| 6 | `Riemann200` | 16 | #29536 | `riemann200_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/` |
| 7 | `VERIF` | 7 | #29192 | — | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` (décision du 26/12 : sous-série entière) |
| 8 | `Geometry` | 9 | #29192, #29467 | `geometry_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` |
| 9 | `JeuDeLaVie` | 12 | #29192, #29507 | `conway_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` |
| 10 | `LINEAR` | 2 | #29518, #29520 | `linear_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` |
| 11 | `Noeuds` | 9 | #28352, #29366, #29548 | `knot_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` |
| 12 | `Serre100` | 34 | #29521, #29525, #29553 | `serre100_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` |
| 13 | `(racine)` | 61 | #28804, #29192, #29450, #29505, #29511, #29515, #29516 | `busybeaver_lean` | `MyIA.AI.Notebooks/IIT/ICT-Series/`, `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/`, `MyIA.AI.Notebooks/Probas/Fondations/`, `MyIA.AI.Notebooks/Probas/Infer/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/`, `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/`, `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/`, `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/`, `MyIA.AI.Notebooks/Search/Part1-Foundations/`, `MyIA.AI.Notebooks/Search/Part5-Frontieres/` |

## 3. La table complète

Colonnes : **carnet** (chemin actuel sous `Lean/`) · **classe** · **destination** · **motif** ·
**lac** (le lac de la sous-série ; `ref.` = référence effective mesurée dans le corps du
carnet, `dir.` = lac de la sous-série quand le carnet ne cite aucun nom de lac) · **liens
entrants** (fichiers de `main` qui citent le carnet, hors catalogue généré et hors `docs/`) ·
**PRs ouvertes qui bloquent**.

### `Analyse` — 30 carnets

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

### `Galois` — 2 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` | le groupe de Galois devient calculable ; sujet : le lake `galois_lean` par ses énoncés — compagnon formel natif | `galois_lean` | 1 | — |
| `Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` | le groupe de Galois devient calculable ; sujet : Le problème inverse de Galois — M₂₃ refermé le 9 août 2026 | `galois_lean, grothendieck_lean` | 18 | #29192 |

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

### `MIMO` — 4 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `MIMO/MIMO-01-Descente-Budget-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Le budget de descente - quand la decroissance borne le nombre de flips | `mimo_lean` | 13 | #29192 |
| `MIMO/MIMO-02-Detection-Flips-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par flips -- le seuil 2 log N sous preuve Lean | `mimo_lean` | 11 | — |
| `MIMO/MIMO-03-Converse-Native-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : le lake `mimo_lean` par ses énoncés — compagnon formel natif | `mimo_lean` | 11 | — |
| `MIMO/MIMO-04-Capstone-Digestion-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Capstone — digérer la détection MIMO par flips | `mimo_lean` | 8 | — |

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

### `(racine)` — 61 carnets

| Carnet | Classe | Destination | Motif | Lac | Liens entrants | PRs bloquantes |
|---|---|---|---|---|---|---|
| `Lean-01-Setup-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Installation et configuration de Lean 4 | `busybeaver_lean` (dir.) | 35 | #29192 |
| `Lean-02-Dependent-Types-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Types Dependants et Calcul des Constructions | `busybeaver_lean` (dir.) | 13 | — |
| `Lean-03-Propositions-Proofs-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Propositions et Preuves | `busybeaver_lean` (dir.) | 17 | — |
| `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Formalized Formal Logic : le laboratoire propositionnel (pont Tweety ↔ Lean) | `formal_logic_lean` | 14 | — |
| `Lean-04-Quantifiers-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Quantificateurs et Logique du Premier Ordre | `busybeaver_lean` (dir.) | 15 | — |
| `Lean-05-Tactics-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Mode Tactique | `busybeaver_lean` (dir.) | 14 | #29192 |
| `Lean-06-Mathlib-Essentials-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Mathlib4 : La Bibliotheque Mathematique | `conway_lean, mathlib_examples` | 22 | — |
| `Lean-07-LLM-Integration-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Integration des LLMs pour l'Assistance aux Preuves | `busybeaver_lean` (dir.) | 15 | — |
| `Lean-07b-Examples-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Exemples Progressifs et Benchmarks | `busybeaver_lean` (dir.) | 9 | — |
| `Lean-08-Agentic-Proving-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Agents Autonomes pour Demonstration de Théorèmes | `busybeaver_lean` (dir.) | 16 | — |
| `Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/Search/Part1-Foundations/` | la conjecture combinatoire devient calculable ; sujet : le programme Erdős et le pattern conjecture-as-sorry | `busybeaver_lean` (dir.) | 5 | — |
| `Lean-09-SK-Multi-Agents-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : Multi-Agents avec Semantic Kernel | `busybeaver_lean` (dir.) | 11 | #29450 |
| `Lean-10-LeanDojo-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : LeanDojo - ML/LLM Theorem Proving | `busybeaver_lean` (dir.) | 17 | — |
| `Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : LeanDojo-v2 : du tracage a la recherche de preuve (Pantograph) | `conway_lean, knot_lean` | 6 | — |
| `Lean-11-TorchLean-Lean.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : TorchLean : Réseaux de Neurones Formellement Vérifiés | `torchlean_lean` | 10 | — |
| `Lean-11b-TorchLean-Python.ipynb` | outil | reste en place | reste dans l'outillage Lean ; sujet : TorchLean : Implémentation Python des Réseaux Vérifiés | `torchlean_lean` | 7 | — |
| `Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/` | l'algèbre linéaire devient calculable ; sujet : Lean-11c : Capstone escalier - l'algebre lineaire d'Axler (sous-serie LINEAR) | `linear_lean` | 5 | #29516 |
| `Lean-12-Sensitivity-Theorem-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/` | la sensibilité devient prouvée ; sujet : Le Théorème de Sensibilité (Huang 2019) | `sensitivity_lean` | 23 | — |
| `Lean-12b-Sensitivity-Theorem-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/` | la sensibilité devient prouvée ; sujet : Théorème de Sensibilité de Huang (companion formel natif) | `sensitivity_lean` | 10 | — |
| `Lean-12c-Tensor-Product-Representations-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Lean-12c : algèbre TPR — binding, unbinding et constituent surgery dans le noyau Lean | `sensitivity_lean` | 7 | — |
| `Lean-13-Kochen-Specker-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Le Théorème de Kochen-Specker (Cabello 18 vecteurs) + Free Will Theorem + Digest CGLMP… | `conway_lean` | 22 | #29192 |
| `Lean-13b-CHSH-Tsirelson-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : la borne de Tsirelson — digestion formelle de la frontière classique/quantique | `conway_lean` | 18 | — |
| `Lean-13c-CHSH-Landau-Saturation-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13c : la saturation de Tsirelson — le témoin de Pauli et le critère de Landau | `conway_lean` | 14 | — |
| `Lean-13d-CHSH-Indeterminisme-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13d : du CHSH au libre arbitre — la route statistique | `busybeaver_lean` (dir.) | 11 | — |
| `Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13e : Le Théorème du Libre Arbitre (Conway-Kochen) | `conway_lean` | 16 | #29192 |
| `Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13f : Corrélation de Bell du vide — OQP 12 | `conway_lean` | 5 | — |
| `Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13g : CGLMP — les mesures optimales sur états maximalement intriqués (digest OQP 27) | `conway_lean` | 4 | — |
| `Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique/` | la borne quantique devient prouvée ; sujet : Lean-13h : Maps PPT et la borne 2(d−1) — OQP 38 | `conway_lean` | 3 | — |
| `Lean-14-Finiteness-Derivatives-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/` | la finitude des dérivées devient prouvée ; sujet : Dérivées symboliques de Brzozowski : la finitude qui garantit le matching linéaire | `conway_lean, finiteness_lean` | 16 | — |
| `Lean-14b-Finiteness-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/` | la finitude des dérivées devient prouvée ; sujet : Finiteness des dérivées de Brzozowski — compagnon kernel Lean | `finiteness_lean` | 6 | — |
| `Lean-15-Lean-Grothendieck-Visuel-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Grothendieck en images | `grothendieck_lean, hecke_lean, serre100_lean` | 8 | — |
| `Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | Lean digère un résultat de géométrie algébrique ; sujet : Monodromie et groupe fondamental — le plan épointé à l'œuvre | `grothendieck_lean, knot_lean` | 4 | — |
| `Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Conway, l'homme et l'oeuvre | `conway_lean` | 15 | #29192 |
| `Lean-16b-Conway-FRACTRAN-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : FRACTRAN, la machine universelle de Conway, sur kernel Lean natif | `conway_lean` | 7 | #29192 |
| `Lean-17-Conway-Bridge-to-Knots-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/` | Lean digère un résultat de théorie des nœuds ; sujet : le pont Conway — du Game of Life (16) à la théorie des nœuds (KNOTS-01/02/03) | `busybeaver_lean` (dir.) | 9 | #29192 |
| `Lean-19-Detection-MIMO-Index-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par index de comptage -- banc d'essai Hoeffding | `busybeaver_lean` (dir.) | 4 | — |
| `Lean-19-Detection-MIMO-Index-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Detection MIMO par index de comptage -- banc d'essai Hoeffding | `busybeaver_lean` (dir.) | 13 | — |
| `Lean-19b-Borne-Chernoff-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Borne de Chernoff pour le BSC -- extension de Lean-19 | `mimo_lean` | 4 | — |
| `Lean-19b-Borne-Chernoff-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Borne de Chernoff pour le BSC -- extension de Lean-19 | `mimo_lean` | 12 | — |
| `Lean-19c-Borne-Bernstein-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (C#) | `busybeaver_lean` (dir.) | 7 | — |
| `Lean-19c-Borne-Bernstein-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (Python) | `busybeaver_lean` (dir.) | 10 | — |
| `Lean-19c-Borne-Bernstein-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Fondations/` | la borne de concentration devient prouvée ; sujet : Lean-19c : borne de Bernstein pour le BSC (Rust) | `busybeaver_lean` (dir.) | 4 | — |
| `Lean-19d-Inference-Bayesian-Beta-Binomial-CSharp.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Infer/` | l'inférence bayésienne devient calculable ; sujet : Lean-19d — Inférence bayésienne Beta-Binomial (C#) | `busybeaver_lean` (dir.) | 4 | — |
| `Lean-19d-Inference-Bayesian-Beta-Binomial-Python.ipynb` | sujet | `MyIA.AI.Notebooks/Probas/Infer/` | l'inférence bayésienne devient calculable ; sujet : Lean-19d — Inférence bayésienne Beta-Binomial (Python) | `busybeaver_lean` (dir.) | 12 | — |
| `Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Capstone — digérer le travail formel de Tao (sous-série ANALYSE) | `busybeaver_lean` (dir.) | 6 | — |
| `Lean-20-Capstone-Digestions-Tao-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : Capstone — digérer le travail formel de Tao (sous-série ANALYSE) | `busybeaver_lean` (dir.) | 26 | — |
| `Lean-21-Capstone-MIMO-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/` | la mesure d'information devient prouvée ; sujet : Capstone — escalier vers la sous-série MIMO (détection par flips, budget de descente et… | `mimo_lean` | 7 | #28804 |
| `Lean-26-Munkres-Tribute-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Hommages/` | hommage : l'œuvre devient un parcours lisible ; sujet : Hommage à James R. Munkres — le cours 18.901 dans Mathlib 4 | `knot_lean, mathlib_examples` | 8 | #29192 |
| `Lean-27-EdgeColoring-Tutte-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/Search/Part5-Frontieres/` | la frontière combinatoire devient calculable ; sujet : coloration d'arêtes et conjecture de Tutte — compagnon formel | `busybeaver_lean` (dir.) | 5 | — |
| `Lean-28-Complex-Structure-S6-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Le problème de Hopf sur S⁶ — digestion d'une preuve constructive mécanisée | `busybeaver_lean` (dir.) | 8 | — |
| `Lean-29-Capstone-Langlands-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Capstone Langlands — l'escalier : de la forme calculée au lac qui la démontre | `geometry_lean, hecke_lean` | 8 | #29515 |
| `Lean-29-Capstone-Langlands-Rust.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/` | Lean digère un résultat de théorie des représentations ; sujet : Capstone Langlands — l'escalier : de la forme calculée au lac qui la démontre | `geometry_lean, hecke_lean` | 5 | — |
| `Lean-33-Distribution-Spaces-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | Lean digère un résultat d'analyse ; sujet : espaces de Schwartz — décroissance et régularité | `calibration_lean` | 8 | #29192 |
| `Lean-36-Structures-Finies-MUH-Lean.ipynb` | sujet | `MyIA.AI.Notebooks/IIT/ICT-Series/` | la structure informationnelle devient prouvée ; sujet : structures mathematiques finies — l'Annexe A de Tegmark en Lean | `tegmark_muh_lean` | 6 | #29192 |
| `Lean-37-Capstone-Serre100-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | Lean digère un résultat de théorie des groupes ; sujet : Capstone — la sous-série « Serre 100 » | `hecke_lean, riemann200_lean, serre100_lean` | 17 | — |
| `Lean-38-Capstone-Geometry-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/` | la preuve géométrique devient exécutable ; sujet : Capstone Geometry — l'escalier d'entrée : de la figure au noyau | `geometry_lean` | 14 | #29511 |
| `Lean-39-Capstone-GOL-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/` | l'automate devient compilable ; sujet : Capstone — la sous-série « GOL » | `conway_lean` | 8 | #29192 |
| `Lean-42-Independance-Arithmetique-BusyBeaver-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/` | la limite de calcul devient une borne prouvée ; sujet : L'indépendance arithmétique, certifiée : PA ne tranche pas une machine de 196 états | `busybeaver_lean, formal_logic_lean` | 7 | — |
| `Lean-42-Independance-Arithmetique-BusyBeaver-Lean-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/` | la limite de calcul devient une borne prouvée ; sujet : Arithmetic independence, certified: PA does not decide a 196-state machine | `busybeaver_lean, formal_logic_lean` | 3 | — |
| `Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/` | la limite de calcul devient une borne prouvée ; sujet : La borne de couverture C(24,14,4) ≥ 20, certifiée en Lean | `busybeaver_lean, covering_lean, formal_logic_lean` | 5 | #29505 |
| `Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python_en.ipynb` | sujet | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/` | la limite de calcul devient une borne prouvée ; sujet : The covering bound C(24,14,4) ≥ 20, certified in Lean | `busybeaver_lean, covering_lean, formal_logic_lean` | 1 | #29505 |

## 4. Les « ambigu » tranchés un à un

Les sept carnets que #29424 avait classés « ambigu » (capstone, atelier, compagnon formel)
sont arbitrés ici. Chaque arbitrage est écrit.

| Carnet | Arbitrage | Destination | Motif |
|---|---|---|---|
| `Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` | outil | reste en place | synthèse transverse des pilotes de digestion : c'est l'outillage lui-même, pas un sujet |
| `Grothendieck/GROTH-03-Atelier-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | atelier pratique sur un sujet : il suit le sujet |
| `Grothendieck/GROTH-04-Companion-Lean.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/` | compagnon formel du lac `formal_groups_lean` : il suit le lac |
| `Lean-20-Capstone-Digestions-Tao-CSharp.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | capstone qui digère le travail formel de Tao : il suit sa série |
| `Lean-20-Capstone-Digestions-Tao-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/` | capstone qui digère le travail formel de Tao : il suit sa série |
| `Lean-37-Capstone-Serre100-Python.ipynb` | ambig | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/` | capstone de la sous-série Serre 100 : il suit sa série |
| `Verif/VERIF-04-Calibration-Lean.ipynb` | outil | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification/` | calibration de la confiance dans les preuves : outillage du harnais, qui suit la sous-série (décision du 26/12) |

## 5. Les « outil » qui restent

Le critère est celui de #29424 : le carnet enseigne **Lean lui-même** (installation, types
dépendants, propositions, quantificateurs, tactiques, Mathlib, agents de preuve, harnais de
confiance) ou est le **compagnon d'outillage** de l'un de ces carnets. Ces 16 carnets restent
dans `SymbolicAI/Lean/`. Deux carnets classés « outil » (`VERIF-01`, `VERIF-04`) ne restent plus :
ils ont suivi la sous-série `VERIF` vers `SciencesCalcul/Informatique/Verification/` le
2026-12-26 (décision sur #29533, point 2a) ; les lacs ne bougent pas.

- `Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb` — Synthese transverse des pilotes de digestion
- `Lean-01-Setup-Lean-Python.ipynb` — Installation et configuration de Lean 4
- `Lean-02-Dependent-Types-Lean.ipynb` — Types Dependants et Calcul des Constructions
- `Lean-03-Propositions-Proofs-Lean.ipynb` — Propositions et Preuves
- `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` — Formalized Formal Logic : le laboratoire propositionnel (pont Tweety ↔ Lean)
- `Lean-04-Quantifiers-Lean.ipynb` — Quantificateurs et Logique du Premier Ordre
- `Lean-05-Tactics-Lean.ipynb` — Mode Tactique
- `Lean-06-Mathlib-Essentials-Lean.ipynb` — Mathlib4 : La Bibliotheque Mathematique
- `Lean-07-LLM-Integration-Lean-Python.ipynb` — Integration des LLMs pour l'Assistance aux Preuves
- `Lean-07b-Examples-Python.ipynb` — Exemples Progressifs et Benchmarks
- `Lean-08-Agentic-Proving-Python.ipynb` — Agents Autonomes pour Demonstration de Théorèmes
- `Lean-09-SK-Multi-Agents-Lean-Python.ipynb` — Multi-Agents avec Semantic Kernel
- `Lean-10-LeanDojo-Lean-Python.ipynb` — LeanDojo - ML/LLM Theorem Proving
- `Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb` — LeanDojo-v2 : du tracage a la recherche de preuve (Pantograph)
- `Lean-11-TorchLean-Lean.ipynb` — TorchLean : Réseaux de Neurones Formellement Vérifiés
- `Lean-11b-TorchLean-Python.ipynb` — TorchLean : Implémentation Python des Réseaux Vérifiés

Trois carnets sont classés « outil » ici alors que #29424 les comptait parmi les sujets ;
l'écart est assumé et dit :

- `Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb` : le laboratoire propositionnel est un
  **pont entre deux formalisations** (Tweety ↔ Lean), donc de l'outillage, pas un sujet nouveau ;
- `Lean-11-TorchLean-Lean.ipynb` et `Lean-11b-TorchLean-Python.ipynb` : TorchLean est un **outil**
  Lean — le lac `torchlean_lean` n'est cité par aucune autre série du dépôt — donc pas un sujet
  qui descendrait ailleurs.

## 6. Les lacs et leurs références de CI

Un lac bouge avec sa série. Pour chaque lac : le chemin actuel, la destination, et les
fichiers de CI à réécrire **dans la PR de déplacement**.

| Lac | Chemin actuel | Destination | `ci_lakes.json` | `lean-ci-matrix.yml` | `lean_births.json` |
|---|---|---|---|---|---|
| `kls_lean` | `Analyse/kls_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse/kls_lean` | **non** | **non** | oui |
| `galois_lean` | `Galois/galois_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/galois_lean` | oui (baseline 0) | oui | oui |
| `geometry_lean` | `Geometry/geometry_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/geometry_lean` | oui (baseline 0) | oui | oui |
| `formal_groups_lean` | `Grothendieck/formal_groups_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean` | oui (baseline 0) | oui | oui |
| `gkdim_lean` | `Grothendieck/gkdim_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/gkdim_lean` | oui (baseline 0) | oui | oui |
| `grothendieck_lean` | `Grothendieck/grothendieck_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | oui (baseline 0) | oui | oui |
| `conway_lean` | `JeuDeLaVie/conway_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean` | oui (baseline 1) | oui | oui |
| `linear_lean` | `LINEAR/linear_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean` | oui (baseline 4) | oui | oui |
| `hecke_lean` | `Langlands/hecke_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/hecke_lean` | oui (baseline 0) | oui | oui |
| `knot_lean` | `Noeuds/knot_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/knot_lean` | oui (baseline 8) | oui | oui |
| `riemann200_lean` | `Riemann200/riemann200_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/riemann200_lean` | oui (baseline 0) | oui | oui |
| `serre100_lean` | `Serre100/serre100_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/serre100_lean` | oui (baseline 0) | oui | oui |
| `busybeaver_lean` | `busybeaver_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/busybeaver_lean` | oui (baseline 0) | oui | oui |
| `calibration_lean` | `calibration_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/calibration_lean` | oui (baseline 0) | oui | oui |
| `combinators_lean` | `combinators_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/combinators_lean` | oui (baseline 0) | oui | oui |
| `covering_lean` | `covering_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/covering_lean` | oui (baseline 0) | oui | oui |
| `differential_lean` | `differential_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/differential_lean` | **non** | **non** | oui |
| `finiteness_lean` | `finiteness_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/CalculScientifique/finiteness_lean` | oui (baseline 0) | oui | oui |
| `formal_logic_lean` | `formal_logic_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/formal_logic_lean` | oui (baseline 0) | oui | oui |
| `mathlib_examples` | `mathlib_examples` | `MyIA.AI.Notebooks/SymbolicAI/Lean/mathlib_examples` | oui (baseline 0) | oui | oui |
| `mimo_lean` | `mimo_lean` | `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory/mimo_lean` | oui (baseline 0) | oui | oui |
| `sensitivity_lean` | `sensitivity_lean` | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/sensitivity_lean` | oui (baseline 0) | oui | oui |
| `tegmark_muh_lean` | `tegmark_muh_lean` | `MyIA.AI.Notebooks/IIT/ICT-Series/tegmark_muh_lean` | oui (baseline 0) | oui | oui |
| `torchlean_lean` | `torchlean_lean` | `MyIA.AI.Notebooks/SymbolicAI/Lean/torchlean_lean` | **non** | **non** | oui |

**Exception du 2026-12-26** (décision sur #29533, point 2a) : la sous-série `VERIF` part vers
`SciencesCalcul/Informatique/Verification/` sans ses lacs — `formal_logic_lean`,
`erc20_lean` (sous `SymbolicAI/SmartContracts/`) et `calibration_lean` gardent leur chemin,
comme le tableau ci-dessus l'indique.

Trois lacs n'ont **aucune référence CI** dans l'arbre : `kls_lean`, `differential_lean` et
`torchlean_lean` — ils ne sont ni dans `scripts/lean/ci_lakes.json`, ni dans les `paths` de
`.github/workflows/lean-ci-matrix.yml`. Leur déplacement n'a donc rien à réécrire, mais leur
build n'est pas déclenché par la CI : c'est à trancher dans la PR de déplacement.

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

Les fichiers **à l'écart** du déplacement, pour chaque carnet, sont mesurés :

| Sous-série | Attestations `twin_pairs.d` | Registre `rust_conformance.d` |
|---|---|---|
| `Analyse` | 4 : `analyse-02b-entropie-shannon.yaml`, `analyse-04-pfr-primitives-c.yaml`, `analyse-08-ramsey-vdw-python-c.yaml`, `analyse-09-tuilage-aperiodique-python-c.yaml` | 3 : `analyse-02b-entropie-shannon.yaml`, `analyse-04-pfr-primitives.yaml`, `analyse-08-ramsey-vdw.yaml` |
| `Galois` | — | — |
| `Grothendieck` | — | — |
| `Langlands` | — | — |
| `MIMO` | — | — |
| `Riemann200` | — | — |
| `VERIF` | — | — |
| `Geometry` | 1 : `geometry-04-dd-ar-c.yaml` | — |
| `JeuDeLaVie` | — | — |
| `LINEAR` | — | — |
| `Noeuds` | 1 : `knots-06-empilements-cercles-c.yaml` | — |
| `Serre100` | — | — |
| `(racine)` | 5 : `lean-19-detection-mimo-index-c.yaml`, `lean-19b-borne-chernoff-c.yaml`, `lean-19c-bernstein-bound-for-the-bsc.yaml`, `lean-19d-inference-bayesian-beta-binomial-c.yaml`, `lean-20-capstone-digestions-tao-c.yaml` | 2 : `lean-19c-borne-bernstein.yaml`, `lean-29-capstone-langlands.yaml` |

## 7. Ce que la PR 1 ne fait pas

- elle **ne déplace aucun carnet** et **ne déplace aucun lac** ;
- elle **n'écrit rien** sous `.claude/` ni sous `.github/` (lecture seule de l'inventaire CI) ;
- elle **ne touche pas** `SciencesCalcul/README.md`, qui reste un README de navigation ;
- chaque PR de déplacement suivra : `git mv`, réécriture des liens par organe, lac et
  références de CI dans la même PR, `lake build` du lac déplacé avec attestation, et comptes
  `sorry` avant/après identiques (`count_code_sorry.py --json`, champ `distinct_code_sorry`).

## 8. Les commandes qui produisent la table

```bash
# corpus
git ls-tree -r --name-only origin/main -- MyIA.AI.Notebooks/SymbolicAI/Lean/ | grep '\.ipynb$'

# liens entrants : un grep sur les noms de base, hors catalogue généré et hors docs/
git grep -o -F -f <basenames> origin/main -- '*.ipynb' '*.md' '*.qmd' '*.yml' '*.yaml' \
  '*.json' '*.py' '*.lean' '*.cs' '*.toml' '*.tex' '*.sh' '*.ps1'

# PRs ouvertes qui bloquent
gh pr list --state open --limit 300 --json number,files

# référence effective à un lac : le nom du lac cherché dans le corps du carnet
git show origin/main:<chemin du carnet> | grep -o '<nom du lac>'

# CI : manifeste, matrice, naissances
git show origin/main:scripts/lean/ci_lakes.json
git show origin/main:.github/workflows/lean-ci-matrix.yml
git show origin/main:scripts/lean/lean_births.json
```
