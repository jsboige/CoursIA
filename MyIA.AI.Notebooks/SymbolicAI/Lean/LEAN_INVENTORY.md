# Inventaire des projets Lean 4 — `SymbolicAI/Lean`

Inventaire transverse des projets de formalisation Lean 4 sous `SymbolicAI/Lean/` (trois lake roots présents sur
le disque ne sont pas encore couverts : `formal_logic_lean`, `tegmark_muh_lean` et
`Serre100/serre100_lean` ; le lake amont tiers
`agent_tests/prover/session_state/reference_docs/stable_marriage/upstream` est hors périmètre),
sur le modèle de [`GameTheory/LEAN_INVENTORY.md`](../../GameTheory/LEAN_INVENTORY.md).
Source de vérité : corps de l'Epic
[#4038](https://github.com/jsboige/CoursIA/issues/4038) + vérification `firsthand` (issue
[#4041](https://github.com/jsboige/CoursIA/issues/4041)) + reconciliation post-issue
[#13215](https://github.com/jsboige/CoursIA/issues/13215) (2026-08-27, après convergence
toolchain 4.32.1). Colonne *sorry (production)* = métrique CI `real` (bascule #11688 — historiquement `standalone-tactic`) via
`scripts/lean/count_code_sorry.py` (champ `distinct_code_sorry` — ne JAMAIS utiliser
`grep -c sorry`, qui sur-compte la prose d'un facteur ≥20×, cf
[anti-regression.md §instruments](../../../.claude/rules/anti-regression.md)).

**Date de refresh** : 2026-08-27 (commit `dbcedc9599`, cycle c.649). Refresh précédent :
2026-07-15 (avant convergence 4.32.1). Ajout ponctuel 2026-09-05 : ligne
`hecke_lean` (#14784, premier lake sur la cible 4.33.0 de #14773 — port pédagogique
FLT, autonomous, 0 sorry) sans refresh complet des autres lignes. Ajout ponctuel
2026-09-06 : ligne `formal_groups_lean` (#14785, deuxième lake 4.33.0 — même ancrage
FLT/pin Mathlib `db584cd`, même forme CI dispatcher que hecke). Passage ponctuel
2026-09-14 : ligne `knot_lean` à v4.33.0 (#15829 — déblocage de la synthèse `Decidable`
de `Knots/Invariant.lean`, troisième lake sur la cible #14773), sans refresh complet
des autres lignes. Ajout ponctuel 2026-09-30 : ligne `iit_lean` (#18599, premier
lake de la série IIT — proxy relationnel de décomposition par coupe, Epic #16781
veine 5 moitié formelle, **sans Mathlib** comme `tegmark_muh_lean`, 0 sorry,
jumeau EN `#4980`), sans refresh complet des autres lignes. Ajout ponctuel
2026-10-18 : module `Hecke/SzpiroPasten.lean` dans `hecke_lean` (grain 6 de
#17969 — énoncé formel du théorème 1.1 Szpiro–Pasten 2026 : factorisation
admissible kernel-prouvée, `szpiroPastenThm11 : Prop` documentée OPEN,
zéro `sorry`, sibling EN), sans refresh du tableau ni des comptes de la ligne
`hecke_lean` (périmés depuis #18723 — au prochain refresh complet).
Déplacement 2026-10-22 (#20649) : `iit_lean` a quitté `SymbolicAI/Lean/` pour
`MyIA.AI.Notebooks/IIT/iit_lean/`, sa série consommatrice ; la ligne du tableau
reste l'état mesuré au 2026-09-30 et ne décrit plus l'arbre courant. Ajout
ponctuel 2026-11-13 : ligne `combinators_lean` (#25061, grain B du pli 4 de
l'Epic Origami #19742 — confluence du système S/K/I par invocation de l'organe
Mathlib `Relation.church_rosser`, pin `db584cd` v4.33.0, 0 sorry, témoin ICT-51),
sans refresh complet des autres lignes. Ajout ponctuel 2026-11-16 : lake `linear_lean` (#24838 Fille 3.1 marche 1 — socle
chapitres 1-2 d'Axler en marches `.lean`, Mathlib v4.33.0, 4 sorry-cibles
d'exercices documentées, tranche FR seule, sans ligne du tableau ni refresh
complet — au prochain refresh).

## Résumé

| Lake | Toolchain | sorry (production) | `.lean` files | Notebook câblé | Classe | Suivi |
|------|-----------|--------------------:|--------------:|---------------:|--------|-------|
| `grothendieck_lean` | v4.33.0 | 0 | 118 | 4 | REF | #1646, #2159 |
| `conway_lean` | v4.33.0 | 1¹ | 72 | 23 | PEDA | #1453, #1651, #2162 |
| `knot_lean` | v4.33.0 | 8² | 15 | 3 | PEDA/REF | #2874, #3003, #14821, #15829 |
| `finiteness_lean` | v4.33.0 | 0 | 4 | 4 | PEDA | #2978, #3111 |
| `sensitivity_lean` | v4.33.0 | 0 | 11 | 5 | PEDA/REF | famille calibration |
| `mimo_lean` | v4.33.0 | 0 | 13 | 3 | PEDA/REF | #10984, #10986 |
| `galois_lean` | v4.33.0 | 0 | 3 | 1 | REF (vendored) | préprint M₂₃ |
| `calibration_lean` | v4.33.0 | 0³ | 9 | 1 | HARNESS | #1764 |
| `mathlib_examples` | v4.33.0 | 0 | 4 | 0 | REF | référence |
| `hecke_lean` | v4.33.0 | 0 | 4 | 0 | PEDA/REF | #14784, #14771 |
| `formal_groups_lean` | v4.33.0 | 0 | 10 | 0 | PEDA/REF | #14785, #14771 |
| `iit_lean` | v4.33.0 | 0 | 3 | 2 | REF | #18599, #16781, #20414 |
| `combinators_lean` | v4.33.0 | 0 | 4 | 1 | PEDA/REF | #25061, #19742 |
| **Total** | — | **9** | **263** | — | — | — |

¹ `conway_lean` : **1 distinct** sorry (cible de prover intentionnelle dans
`Conway/Life/HashlifeCorrectness.lean` — sous-but auto-contenu destiné au harnais de preuve
`agent_tests/prover/`, pas une régression de contenu). L'inventaire 2026-07-15 affichait
« 4 sorry » — c'était l'époque où les 4 cibles tactic `p4_half_steps_compose` /
`p4_succ_membership` / `p5_large_n_jump` / `p5_inductive_step` étaient encore ouvertes. **3
ont été closes** (P4 décomposé en `p4_double_nine_shape` / `p4_wave1_ih` / `p4_wave2_ih`
sorry-free, vérifié par `lake build Conway.Life` post-#4780), seule `HashlifeCorrectness`
reste en cible prover. Régression de compte documentée et HONNÊTE — pas un défaut.
² `knot_lean` = **research-HOLD** : théorie des nœuds (#2874). Compte **mesuré le 2026-09-14 sur
l'arbre rebasé de #15440 (rebase sur `origin/main@be4207002`)** : **8 distincts**
(`count_code_sorry.py --json`, champ `distinct_code_sorry`),
soit `0 (Basic) + 2 (Reidemeister) + 0 (Invariant, post-#15082) + 4 (Conway) + 2 (Lidman)
+ 0 (Mathlib) = 8`. La baseline CI `knot_lean` de la matrice `ci_lakes.json` porte la même valeur (`sorry-baseline: "8"`).
**2** des 8 restants sont des **définitions non définies**
(`IsSmoothlySlice`, `IsTopologicallySlice := sorry`, Conway), les **6** autres des
sorries de théorèmes (2 bornes Conway restantes, 2 `reidemeister_theorem`, 2 Lidman) —
`Invariant.lean` est sorry-free, marquee `tricolorable_invariant` prouvé (#11958).
Le pont GF(3) Path B (`triColorFoxCondition_iff_sum_mod_three`) est **prouvé** (#3003,
sorry net-zéro vs `main`) et `trefoil_not_unknot` **prouvé** (#8766). Niveau recherche, pas un
gap pédagogique.

**Évolution documentée** (3 → 12 → 11 → 10 → 8) — n'est PAS une régression silencieuse :
- **3** (inventaire 2026-07-15) → **12** (2026-08-27, montée initiale recherche HOLD)
- **12 → 11** (2026-08-28, #8766 `trefoil_not_unknot` + #11227 `fox`/`col` §9.1)
- **11 → 10** (2026-09-09, #15082 `unknottingNumber` par `Nat.sInf`, baseline CI recalibrée)
- **10 → 8** (2026-09-13, #15440 : `conway_trivial_alexander` + `KT_trivial_alexander`, les
  deux bornes d'Alexander de `Conway.lean`, baseline CI recalibrée à `"8"`)

**Pourquoi un seul pas `10 → 8`, et non `10 → 9 → 8`** — le split de #14821 prévoyait deux
unités (unité 2 : `conway_trivial_alexander` pour `10 → 9` ; unité 3 : `KT_trivial_alexander`
pour `9 → 8`). L'unité 3 a été livrée en PR #15460, mais **mergée dans la base de #15440**
(`baseRefName: lean/2874-conway-proof-split`, merge commit `62286af5d1b4`,
2026-09-11T14:09:57Z), **pas dans `main`** : `git merge-base --is-ancestor 62286af5d1b4
origin/main` est **faux**, et `main` mesure 10 tant que #15440 n'est pas mergée. Les deux
théorèmes sont donc dans le diff de #15440, qui porte seul `10 → 8`. À retenir : un
`state: MERGED` sur une PR dont la base est une autre branche de PR ne dit **rien** de son
atterrissage sur `main`.

Cette unité de synchronisation aligne la présente table et `knot_lean/README.md` sur l'état
**mesuré à la tête de #15440** — c'est-à-dire l'état que `main` prendra quand #15440 mergera.
Cf. `knot_lean/README.md` pour la trace par fichier.
³ `calibration_lean` est un **composant de harnais** (prover calibration, déplacé depuis
GameTheory, #1764). Les `· sorry` inline de `Calibration/Nash.lean` sont un **fixture de
test intentionnel** (le harnais doit gérer un *sorry-increase* 1→2 sans régression) — pas
du code de production, donc *sorry (production) = 0*.

---

## Par lake

### 1. grothendieck_lean — REFERENCE (recherche)

**Objectif** : formalisation étendue de résultats à la Grothendieck (topos, sites,
faisceaux, topologie dense, foncteur constant, lemme d'Yoneda, conservativité).

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 118 (vs modules déclarés dans l'inventaire 2026-07-15 — la
  mesure instrument brute inclut les sous-modules d'`umbrella` + les EN-siblings ;
  l'inventaire 2026-07-15 ne détaillait que l'umbrella et ses sous-modules)
- **sorry (production)** : **0** — entièrement prouvé à la création. Build SUCCESS.
- **Notebook câblé** : série SymbolicAI/Lean (cf. colonne du Résumé).
- **Suivi** : Epic #1646, #2159 (Phase 6-8).
- **i18n** : majorité de modules EN-siblings livrés (type-B EN-canoniques basse
  priorité). Cf. `I18N_INVENTORY.md §1.10`.

### 2. conway_lean — PEDAGOGIQUE (hommage Conway)

**Objectif** : hommage à John Conway — Doomsday, FRACTRAN, Look-and-Say, Nim, Angel,
Game of Life / Hashlife, Free Will Theorem (Kochen-Specker 18-vecteurs).

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 72 (vs modules déclarés 2026-07-15 — cf. note ¹ du Résumé)
- **sorry (production)** : **1 distinct** (cible prover dans `HashlifeCorrectness.lean`,
  le reste du Life est prouvé ; Doomsday/FRACTRAN/FreeWillTheorem/Look-and-Say/Nim
  prouvés 0 sorry).
- **Notebook câblé** : série Conway (la plus câblée du parc ; écart avec
  l'inventaire 2026-07-15 : notebook dual FR/EN compté double).
- **Suivi** : Epic #1453, #1651 ; Conway P5 (#2162) = research-HOLD.
- **i18n** : quasi-totalité de modules EN-siblings livrés — `HashlifeCorrectness.lean` (3790 L) reste
  sans sibling (cible prover, pas un grain i18n). 5 grains type-C clean restants
  (Doomsday/Fractran/FreeWillTheorem/LookAndSay/Nim — bilingue inline à splitter, sous
  greenlight #4980).

### 3. knot_lean — PEDAGOGIQUE / REFERENCE (research-HOLD)

**Objectif** : théorie des nœuds — tricolorabilité, polynôme d'Alexander, mutants, slicing,
théorème de Conway.

- **Toolchain** : `leanprover/lean4:v4.33.0` (migration #14773/#15829) · **Dépendance** : Mathlib4
- **`.lean` files** : 15 (vs modules déclarés 2026-07-15 — cf. EN-siblings comptés
  dans la mesure brute)
- **sorry (production)** : **8 distincts** (16 code_sorry bruts = 8 FR + 8 EN,
  dédoublonnés via `count_code_sorry.py distinct_code_sorry`) — recherche-HOLD,
  évolution 3 (2026-07-15) → 12 (2026-08-27) → 11 (2026-08-28, mesure
  canonique post-#11211/#11227) → 10 (2026-09-09, #15082) → **8** (2026-09-13,
  #15440, les deux bornes d'Alexander de `Conway.lean`). Majorité = `:= sorry`
  sur définitions non définies.
- **Notebook câblé** : `Lean-17a/17b/17c` (mesuré 2026-09-14 :
  `grep -rl knot_lean --include=*.ipynb` → 17a/17b/17c câblés, `Lean-24`/`Lean-26`
  ne citent le lake qu'en prose ; aucun notebook EN-sibling n'existe).
- **Suivi** : #2874 (mandate-C trio MERGED #3997/#3999/#4003), #3003 (Path B GF(3) SHIPPED).
- **i18n** : tous les modules EN-siblings livrés (#6429/#6440 par po-2025).

### 4. finiteness_lean — PEDAGOGIQUE (autonome, sans Mathlib)

**Objectif** : dérivée symbolique de Brzozowski + théorème de finitude (1964) — base de
la terminaison et complexité linéaire des reconnaisseurs modernes non-backtracking.

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : **Lean core seul
  (sans Mathlib)**
- **`.lean` files** : 4 (vs module umbrella déclaré 2026-07-15 — umbrella + modules
  substance + EN-sibling comptés)
- **sorry (production)** : **0** — tout est prouvé ou illustré par `#eval`. Build SUCCESS.
- **Notebook câblé** : écart avec la déclaration 2026-07-15 (cf. note conway).
- **Suivi** : Epic #2978 (livrable C), PR #3018, MERGED.
- **i18n** : couverture partielle en modules EN-siblings (`Basic_en.lean` livré, `Finiteness.lean`
  root umbrella aglistique). Couverture mixte : agrégateur bilingue inline `Finiteness.lean`
  (Option B historique pré-#4980) + sibling pair substance `Finiteness/Basic.lean` ↔
  `Finiteness/Basic_en.lean` (Option A post-#4980).
- **Caveat build** : `lake build Finiteness` est **autonome** — ne participe pas au
  WDAC workaround (pas de `.lake` Mathlib à réutiliser, pas de `cache get` cross-lake).

### 5. sensitivity_lean — PEDAGOGIQUE / REFERENCE

**Objectif** : analyse de sensibilité / calibration (proche de la famille calibration).

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 11 (vs modules déclarés 2026-07-15)
- **sorry (production)** : **0**. Build SUCCESS.
- **Notebook câblé** : supérieur à la déclaration 2026-07-15.
- **Suivi** : famille calibration.

### 6. mimo_lean — PEDAGOGIQUE / REFERENCE (NOUVEAU inventaire)

**Objectif** : détection MIMO par descente à flips (Papailiopoulos, 2026 — issue
#10984). Port formel de l'algorithme Proposition 9.1 (Lemme 5.1 LMMSE + Lemme 11.1
coût d'un flip).

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4 + lake externe
  `YuanheZ/lean-stat-learning-theory` (v4.32.0, Apache 2.0, cf. Phase 3b `Converse.lean`)
- **`.lean` files** : 13 — `Descent.lean` (Phase 1, sans Mathlib) + `Objective.lean`
  (Phase 2, Mathlib) + `Lmmse.lean` (Phase 3a, LMMSE) + `Converse.lean` (Phase 3b,
  lean-stat-learning-theory) + EN-siblings.
- **sorry (production)** : **0** — Proposition 9.1 forme abstraite prouvée.
- **Notebook câblé** : cf. `MyIA.AI.Notebooks/ML/lean_mimo_*`.
- **Suivi** : #10984 (issue), #10986 (migration toolchain).
- **i18n** : convention i18n #4980 (docstrings FR par défaut, sibling `_en` namespace
  `Mimo_en` anti-collision). EN-sibling à confirmer via `check_i18n_siblings.py --all`.

### 7. galois_lean — REFERENCE (vendored M₂₃)

**Objectif** : formalisation Lean 4 de la preuve que M₂₃ est un groupe simple
(cardinalité 10 200 960) — port vendored de [`KitaKen1/finite-simple-groups-lean`](https://github.com/KitaKen1/finite-simple-groups-lean)
(Apache-2.0). Le **résultat de groupe de Galois sur ℚ** lui-même (Poonen et al.,
arXiv:2608.08538, 9 août 2026) est **cité, non formalisé** — Magma propriétaire requis
pour l'identification `23T5 = M23` que la couche proof-assistant ne reproduit pas.

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 3 — `Galois/M23Lean4Web.lean` (8115 L, single-file vendored),
  `Galois.lean` (agrégateur racine), plus EN-sibling à venir.
- **sorry (production)** : **0** (mode `real`, comptage Lean-aware) — 0 `sorry`
  tactique, 0 `native_decide`, 0 `axiom` déclaré. `Sporadic.card_M23` et
  `Sporadic.simple_M23` prouvés par chaîne de stabilisateurs à certificats
  (Schreier–Sims matérialisé).
- **Emplacement** : depuis le déplacement du 2026-12-16 (#29533), la série Galois et son lac
  vivent sous `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/` — hors du périmètre
  `SymbolicAI/Lean/` que couvre cet inventaire ; l'entrée est conservée pour la traçabilité.
- **Notebook câblé** : `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb`.
- **Suivi** : préprint #2608.08538 (cf. `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/galois_lean/README.md`).
- **i18n** : EN-sibling à venir (EPIC #4980).
- **Caveat build** : `lakefile.toml` utilise la forme **bare** + agrégateur racine (la
  forme `globs = #[Galois.*]` déclenche un quirk trace *job-computation* sous lake
  v4.31.0-rc1, depuis résolu par le bump 4.32.1 — à reverifier sur la 4.32.1).

### 8. calibration_lean — HARNESS (prover calibration)

**Objectif** : composant du harnais de calibration du prouveur (cibles de test pour le
prover, déplacé depuis GameTheory).

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 9 (vs modules déclarés 2026-07-15)
- **sorry (production)** : **0** (les `· sorry` inline sont un fixture de test intentionnel,
  voir note ³ du Résumé).
- **Notebook câblé** : cible de calibration (cf. colonne du Résumé). 0 pédagogique.
- **Suivi** : #1764.

### 9. mathlib_examples — REFERENCE

**Objectif** : exemples de référence illustrant l'usage de Mathlib.

- **Toolchain** : `leanprover/lean4:v4.33.0` · **Dépendance** : Mathlib4
- **`.lean` files** : 4 (vs module déclaré 2026-07-15)
- **sorry (production)** : **0**.
- **Notebook câblé** : 0 (référence).
- **Suivi** : référence (pas d'issue dédiée).
- **i18n** : couverture partielle en modules EN-siblings (`Basic_en.lean` livré #6664 ; umbrella
  `MathLibExamples.lean` aglistique).

---

## Classes (taxonomie Epic #4038)

| Classe | Définition | Lakes |
|--------|-----------|-------|
| **PEDA** | Pédagogique (enseigne un concept, destiné aux étudiants, notebooks compagnons) | conway_lean, knot_lean, finiteness_lean, sensitivity_lean, mimo_lean |
| **REF** | Formalisation de référence / recherche (pas directement pédagogique) | grothendieck_lean, galois_lean, mathlib_examples |
| **HARNESS** | Composant de harnais (prover calibration / test fixture) | calibration_lean |
| **SCAFFOLD** | Échafaudage partiel / en cours | _(aucun — tous sont buildables)_ |

## Notes transverses

- **WDAC workaround** (Windows Defender Application Control bloque `clang.exe` + `lake exe
  cache get`) : tous les lakes Mathlib se construisent en réutilisant le `.lake` d'un lake
  frère binairement compatible (wholesale `cp -r sibling/.lake` + `lake-manifest.json`), à
  condition d'une révision Mathlib identique. Cohorte v4.32.1 (calibration, conway,
  finiteness, galois, grothendieck, knot, mathlib_examples, sensitivity, mimo + cohortes
  voisines `kelly`, `planning`, `perceptron`, `astar`, `erc20`, `argumentation`, `minimax`,
  `sudoku`, `cooperative`) ; cohorte v4.30.0-rc2 historique (`decision_theory` — pin
  Mathlib cf. lakefile.lean).
- **`SymbolicAI/Lean/examples/llm_assisted_proof.lean`** (2 `sorry`) est un *exemple
  pédagogique* (non production) — non compté dans le tableau ci-dessus.
- **`finiteness_lean`** est **core-only** (sans Mathlib) — ne participe pas au WDAC
  workaround. Cf. `finiteness_lean/README.md §État`.
- **Convergence toolchain 4.32.1** (cf. #13121 Epic digestion, audit 2026-08-26) : les
  9 lakes `SymbolicAI/Lean` sont désormais unifiés sur `v4.32.1`. Les READMEs
  `conway_lean`, `knot_lean`, `finiteness_lean`, `galois_lean` portaient encore des toolchain
  obsolètes (v4.31.0-rc1, v4.32.0) avant la reconciliation #13215. *(Section datee : cet etat est celui du 2026-08-26 ; le parc est depuis passe a `v4.33.0`, cf. EPIC #14773.)*

## Changements vs inventaire 2026-07-15 (ai-01 / po-2024)

| Métrique | 2026-07-15 | 2026-08-28 | Δ | Sens |
|----------|----------:|----------:|---|------|
| **Lakes trackés** | 7 | 9 | +2 | `mimo_lean` et `galois_lean` étaient omis — gap comblé |
| **Total `.lean` files** | ~38 (modules umbrella) | 249 | ×6.6 | comptage par instrument, inclut sous-modules + EN-siblings (cf. note ¹) |
| **Total sorry (production)** | 7 distincts | **12 distincts** (mesure 2026-08-28, knot 3→12→11 + conway 4→1) | +5 | knot 3→12 (recherche) puis 12→11 (#8766, #11227 — l'inventaire suit avec un cycle de retard, cf. #13312) ; conway 4→1 (régression résolue + recherche) |
| **Toolchain unique** | v4.31.0-rc1 / v4.32.0 mêlés | v4.32.1 (sauf `decision_theory` core-only) | unifié | convergence 4.32.1 #10986, #11256, #11307, #11325 |

## Vérification c.649 (post-PR #13235)

Re-mesure après livraison de la PR pour ancrer la date de refresh dans un SHA vérifiable :

- **SHA source** : `068093459` (c.649 livraison PR #13235) + `dbcedc9599` (main à c.649).
- **Cycle worker** : `myia-po-2026:CoursIA-2` c.649 (114ᵉ narrow), G-VAR-1 TENU après 6 cycles de coordination seule.
- **PR parente** : #13235 (`docs(lean,#13215)`), issue #13215 (reconciliation post-convergence toolchain 4.32.1).
- **Re-mesure instrument canonique** : `python scripts/lean/count_code_sorry.py --json` (champ `distinct_code_sorry`) — totals inchangés vs mesure pré-PR (cf. tableau Résumé ci-dessus). Le re-push `force-with-lease` pour re-trigger CI PR gate n'a pas touché les `.lean` ni les `lakefile.toml` des 9 lakes — strictement la documentation markdown.

