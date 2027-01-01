# Inventaire des projets Lean 4 — `GameTheory`

Inventaire transverse de tous les projets de formalisation Lean 4 sous `GameTheory/`.

Réconcilié le 2026-08-26 contre les pins effectifs (`lean-toolchain`, `lake-manifest.json`) et le
module-set réel du disque (issue #13138). Ligne `conway_cgt_lean` re-synchronisée le 2026-09-28
(bande 4.33, PR #18298). Comptes `sorry` mesurés avec l'instrument canonique
`scripts/lean/count_code_sorry.py --json` (champ `distinct_code_sorry`), jamais `grep -c sorry`.

**Ré-derivation mécanique du 2026-10-29 (issue #21765).** La carte s'était arrêtée au 2026-08-26 :
les `lean_lib` déclarées depuis — `Abstraction`, `ProgramGames`, `StackelbergBilevel` et les six
`Approval*` de `social_choice_lean_peters` — n'y étaient jamais entrées : **9 bibliothèques** et
leurs fichiers de preuve restaient invisibles pour qui lisait la carte. Les périmètres ci-dessous sont dès
lors re-dérivés des lakefiles par `scripts/lean/check_lean_inventory.py`, qui échoue dès qu'une
bibliothèque déclarée n'est plus nommée par la carte (contrôle CI :
`scripts/lean/tests/test_check_lean_inventory.py`).

**Ré-derivation du 2026-11-05 (issue #21765).** Le contrôle CI ci-dessus échouait sur `main`
depuis le 2026-11-04 : la 9ᵉ `lean_lib` du package `game_theory_lean`, `CongestionGames` (grain
#24423), n'était pas nommée par la carte. La ligne ci-dessous est re-derivée du lakefile, comme
les précédentes — le contrôle est le même, et il est vert.

## Résumé

**Lakes actifs (10)** :

| Répertoire | Toolchain | sorry (production) | Modules | Statut |
|-----------|-----------|--------------------|---------|--------|
| `game_theory_lean` | v4.33.0 | 0 | StableMarriage + CooperativeGames + Swaps + Abstraction + StackelbergBilevel + CongestionGames + LegalLoophole (33 `.lean` FR+EN, lakefile et umbrellas compris ; `SocialChoice`, `RepeatedGames` et `ProgramGames` en sont ressortis, #24183) | COMPLET (EPIC #4365) |
| `Dynamics/dynamics_lean` | v4.33.0 | 0 | RepeatedGames + ProgramGames (24 `.lean` FR+EN, lakefile et umbrellas compris) | COMPLET — lake autonome depuis #24183 ; CI clé `dynamics` ; dernier `sorry` fermé (passe 40, #1453) |
| `SocialChoice/social_choice_core_lean` | v4.33.0 | 0 | SocialChoice : 10 FR + 9 `_en` + umbrella + 1 smoke (22 `.lean`, lakefile compris) ; 129 théorèmes/lemmes (modules FR, mesurés par le capstone GT-21) | COMPLET — lake autonome depuis #24183 (T3) ; CI clé `socialchoicecore` |
| `lean_game_defs` | v4.33.0 | 0 | 12 (6 FR + 6 `_en`) | COMPLET (defs partagés) |
| `lean_game_defs_ext` | v4.35.0 | 0 | 29 (15 FR + 14 `_en`) | COMPLET |
| `minimax_lean` | v4.33.0 | 0 | ZeroSum + Concavity + SionApplication (+ `_en`) | COMPLET |
| `assignment_lean` | v4.33.0 | 0 | Definitions / Duality / KuhnMunkres / Optimality (+ `_en`) | COMPLET (#12598) |
| `asymmetric_information_lean` | v4.35.0 | 0 | Lemons / Signaling / Screening / MiyazakiWilson / BayesianLink (+ `_en`) | COMPLET (Epic #12844) |
| `SocialChoice/social_choice_lean_peters` | v4.32.1 | 0 | PetersTour (+ `_en`) + ApprovalDefs/Core/Pareto/Quota/Consensus/Payment (14 `.lean` FR+EN) | Tour de référence + core d'approbation (#17988) |
| `conway_cgt_lean` | v4.33.0-rc1 | 0 | CGTTour (+ `_en`) | Tour de référence |

**Tombstones (absorbés, EPIC #4365)** :

| Répertoire | Devenir |
|-----------|---------|
| ~~`cooperative_games_lean`~~ | **Supprimé** (rm #6587) → [`game_theory_lean/CooperativeGames/`](game_theory_lean/CooperativeGames/) |
| `social_choice_lean/` | Lake retiré (#24183, T3) ; coquille documentaire toujours présente avec 3 Markdown. Le guide de parcours est intégré dans [`docs/curriculum/symbolic-formalization.md`](../../docs/curriculum/symbolic-formalization.md#lean-pour-le-choix-social--trois-parcours), les choix de conception et le portage dans le [README canonique du lake](SocialChoice/social_choice_core_lean/README.md#choix-de-conception-et-sources). Retrait des Markdown et du répertoire différé jusqu’à reprise des liens entrants et mise à jour de la navigation du hub et du site. |
| ~~`repeated_games_lean`~~ | Absorbé (#6146) → [`Dynamics/dynamics_lean/RepeatedGames/`](Dynamics/dynamics_lean/RepeatedGames/) — coquille retirée du disque (#4362) |

Note : `SymbolicAI/Lean/examples/llm_assisted_proof.lean` (2 sorry) est un exemple pédagogique, pas du code de production. `asymmetric_information_lean` porte 2 *naive* sorry (prose/docstrings) pour 0 vrai sorry de code.

**Série hommage Conway déplacée** : `conway_lean/` (hommage Conway — Doomsday, FRACTRAN, Look-and-Say, Nim, Angel) a été déplacé vers [`SciencesCalcul/Informatique/Automata/conway_lean/`](../SciencesCalcul/Informatique/Automata/conway_lean/) car il formalise des résultats Conway moins connus (pas du contenu game-théorique en soi). Les cibles de calibration du prover définies dans `agent_tests/prover/config.py` suivent le nouveau chemin.

**Calibration déplacée** : `calibration_lean/` a été déplacé vers [`SymbolicAI/Lean/calibration_lean/`](../SymbolicAI/Lean/calibration_lean/) (issue #1764) car c'est un composant de harnais prover, pas du contenu game-théorique.

---

## Par lake

### 1. game_theory_lean

**EPIC #4365 (phase 4)** : lake cible multi-module, pôle d'absorption GT 6→2. A absorbé :
`stable_marriage_lean/` (supprimé, PRs #5904/#5905/#5910/#5911/#5913), `cooperative_games_lean/`
(rm #6587), `social_choice_lean/` (#6058), `repeated_games_lean/` (#6146). Le lake porte
également `Swaps` (grain #12222, compagnon du notebook GameTheory-03a).

Le lake a encore gagné trois `lean_lib` après la réconciliation du 2026-08-26, restées hors carte
jusqu'à la re-derivation du 2026-10-29 (#21765) : `Abstraction` (grain #12204, opération 2),
`ProgramGames` (grain #15176, EPIC #15062 « Math for AI Safety ») et `StackelbergBilevel`
(grain #21221). Les trois sont `@[default_target]` : `lake build` les compile.

Une quatrième `lean_lib` est venue après cette re-derivation : `CongestionGames` (grain #24423,
9ᵉ cohorte du package, critère 4 de #21927, le 2026-11-04) — la borne élémentaire 2× du prix de
l'anarchie pour l'équilibre minimisant le potentiel de Rosenthal. Elle est `@[default_target]`
comme les trois autres, et n'était pas nommée par la carte : le contrôle CI `check_lean_inventory`
échouait depuis son merge (voir la re-derivation du 2026-11-05, en tête de document).

Une cinquième suit dans le même mouvement : `LegalLoophole` (grain #25686, 10ᵉ cohorte, distillation
Lexifina) — modèle jouet « règles fiscales comme jeu formel » : 3 comptes, 4 coups, sémantique
exécutable `step`/`run` sur `Option`, **volontairement sans Mathlib** (compilable en quelques
secondes par `lean` seul). Ce n'est pas une absorption : lib neuve, compagnon du carnet
`GameTheory-23-Loopholes-Fiscaux-Lean-Python`. Contrairement aux huit autres elle n'est pas
`@[default_target]` — la jambe CI `gametheory` la couvre via les globs `game_theory_lean/**.lean`
du manifeste.

Une `lean_lib` a pris le chemin inverse : `SocialChoice` a **quitté** le package le 2026-11-08
(#24183, T3) pour le lake autonome
[`SocialChoice/social_choice_core_lean/`](SocialChoice/social_choice_core_lean/), qui suit
désormais ses carnets consommateurs (doctrine R1, arbitrage user du 2026-11-02). La jambe CI
`gametheory` ne couvre plus le choix social (clé `socialchoicecore`). Contenu et tombstone : §3.

`RepeatedGames` et `ProgramGames` ont ensuite suivi le même chemin (#24183) vers
[`Dynamics/dynamics_lean/`](Dynamics/dynamics_lean/), à côté des carnets Dynamics qui les consomment
(§1 bis). Les deux libs sortent ensemble parce que `ProgramGames` importe `RepeatedGames.Stage`.
Le package porte donc **7** `lean_lib`.

**Objectif** : formaliser le curriculum GameTheory — jeux coopératifs (Shapley, cœur), mariage stable de Gale-Shapley, chemins d'échange sur jeux ordinaux 2×2, dette d'exploitabilité et abstraction, jeu de Stackelberg, jeux de congestion, règles fiscales comme jeu. Le choix social (Arrow, Sen, électeur médian) vit dans le lake autonome `SocialChoice/social_choice_core_lean/` depuis #24183.

**Toolchain** : v4.33.0 | **Dépendances** : Mathlib4

| Groupe de modules | sorry | Contenu |
|--------------|-------|---------|
| `StableMarriage/` (5 FR + 5 `_en`) | 0 | algorithme GS, terminaison, stabilité, `exists_isManOptimal`, `woman_pessimal`, treillis de Knuth + réfutations d'anciens énoncés faux |
| `CooperativeGames/` (3 FR + 3 `_en`) | 0 | jeux à transferts (TU), Core, `bondareva_shapley : Core.Nonempty ↔ Balanced`, valeur de Shapley (décomposition de Möbius), machinerie de séparation par cônes |
| `Swaps/` (FR-only) | 0 | `Table`, générateurs adjacents, certificat de chemin, `distance_dilemme_chicken` |
| `Abstraction/` (1 FR, sans jumeau `_en`) | 0 | dette d'exploitabilité d'un duel 2×2 à coefficients entiers (`dette`, `encadrement`, `dette_nonneg`, `selle_dette_nulle`) ; contre-exemple certifié `raffinement_aggrave_la_dette` — raffiner une abstraction peut aggraver la dette retransportée (grain #12204) |
| `StackelbergBilevel/` (1 FR, sans jumeau `_en`) | 0 | duopole de Stackelberg en rationnels (demande linéaire, coûts marginaux constants) : réaction de Cournot et point fixe (`cournot_reaction_fixed_point`), forme close du suiveur (`stackelberg_follower_eq_reaction`), avantage du premier entrant (`first_mover_advantage_at_default`) (grain #21221) |
| `CongestionGames/` (1 FR, sans jumeau `_en`) | 0 | prix de l'anarchie des jeux de congestion atomiques à coûts linéaires, sur `Nat` sans fraction : potentiel de Rosenthal sous forme doublée `Phi' = sum_e a_e x_e (x_e + 1)`, identité d'exactitude (`potential_exchange`), minimiseur du potentiel qui est équilibre de Nash (`minPotential_isNash`), borne `cost_minPotential_le_two` (l'équilibre potentiel-minimal coûte au plus 2× l'optimum social) + deux témoins `decide` (`w2Good`/`w2Bad`, `w3Bad`) (grain #24423) |
| `LegalLoophole/` (1 FR, sans jumeau `_en`, **sans Mathlib**) | 0 | règles fiscales comme jeu formel (distillation Lexifina, #25686) : comptes cash/traditionnel (pre-tax + basis)/Roth, 4 coups dont la conversion taxée au pro-rata `convertTax = n * pretax / (pretax + basis)`, sémantique exécutable `step`/`run` sur `Option` ; `wealth_conservation` (aucun coup ne crée d'argent), `cash_floor` → `roth_ceiling` (le Roth final est plafonné par l'état initial + budget annuel, à toute profondeur), `backdoor_exists`/`backdoor_optimal` (le témoin non-déductible + conversion atteint exactement le plafond sans taxe : optimal) + deux `#eval` témoins (IRA vide : taxe 0 ; IRA sale : pro-rata 2) |

**Compilation** : `lake build` — SUCCESS. CI : `lean-ci-matrix.yml` (clé `gametheory` ; `SocialChoice/` n'en fait plus partie depuis #24183 T3 — sa jambe est la clé `socialchoicecore`, sur le lake autonome).

**Preuves clés** :
- `gale_shapley_stable` — PR #1194 ; `exists_isManOptimal` (honnête, via poids minimal sur le demi-treillis des jointures) ; `woman_pessimal` — PR #1521 ; `meetSpouse_injective` / `joinSpouse_injective` — PR #1522
- `no_cross_match_is_false` / `doctor_optimal_eq_top_is_false` — réfutations vérifiées au kernel d'anciens énoncés faux
- `bondareva_shapley` (`Core.Nonempty ↔ Balanced`) — prouvé intégralement, aucun axiome ajouté (tranches compactes + Weierstrass, #3954)
- `raffinement_aggrave_la_dette` / `stackelberg_follower_eq_reaction` — théorèmes-phare de `Abstraction` et `StackelbergBilevel`, tous deux 0 sorry (`distinct_code_sorry = 0` par module, instrument canonique)
- `cost_minPotential_le_two` — théorème-phare de `CongestionGames` (grain #24423) : l'équilibre qui minimise le potentiel de Rosenthal coûte au plus deux fois l'optimum social, en entier sur `Nat` ; 0 sorry (`distinct_code_sorry = 0` par module, instrument canonique)
- `backdoor_optimal` — théorème-phare de `LegalLoophole` (grain #25686) : la séquence backdoor (contribution non déductible puis conversion) atteint exactement le plafond de `roth_ceiling` sans payer de taxe — témoin et borne coïncident, le plan trouvé par la recherche bornée est optimal ; 0 sorry, 0 axiome ad hoc, sans Mathlib

---

### 1 bis. Dynamics/dynamics_lean

Lake autonome sorti de `game_theory_lean` par #24183 (doctrine R1 : un lake vit avec la sous-série qui le
consomme). Il porte les jeux répétés et les jeux de programmes des carnets `Dynamics/`.

**Toolchain** : v4.33.0 | **Dépendances** : Mathlib4

| Groupe de modules | sorry | Contenu |
|--------------|-------|---------|
| `RepeatedGames/` (6 FR + 6 `_en`) | 0 | `grim_trigger_sustains_iff` (théorème-phare, 0 sorry) ; `folk_theorem_discounted` est prouvé par une construction gloutonne de poids, avec `δ* = 3/4` (`Folk.lean` et son miroir, fermé par le harnais — passe 40, #1453) ; `panel_partial_coop_tendsto` est prouvé sans sorry (`Panel.lean` et son miroir, terrain P3 fermé par le harnais — passe 36, #1453) |
| `ProgramGames/` (4 FR + 4 `_en`) | 0 | équilibre en programmes borné (Barasz et al. 2014, arXiv:1401.5577 ; Critch 2016, arXiv:1602.04184) : noyau L1 `outcome_probeBot_probeBot` / `programNash_probeBot_probeBot` / `probeBot_unexploitable_in_family` / `probeBot_exploited_by_exploiterBot` ; agents à budget explicite (`Bounded.lean`) ; FairBot par le théorème de Löb (`FairBot.lean`, `fairBot_fairBot_cooperation`) (grain #15176) ; cadre de Kripke et lemme de Payor (`Payor.lean`) |

**Compilation** : `lake build` en CI (`lean-ci-matrix.yml`, clé `dynamics`).

**Preuves clés** :
- `grim_trigger_sustains_iff` — FORMAL-CERTIFIED, 0 sorry
- `programNash_probeBot_probeBot` — noyau de l'équilibre en programmes borné ; `fairBot_fairBot_cooperation` — coopération par le théorème de Löb

---

### 2. ~~cooperative_games_lean~~ — Supprimé (rm #6587)

> **Lake standalone supprimé** (commit `522c450e9`, PR #6587). Modules `Basic` / `ConeKernel` /
> `Shapley` (+ jumeaux `_en`) absorbés byte-identique dans
> [`game_theory_lean/CooperativeGames/`](game_theory_lean/CooperativeGames/) (EPIC #4365). La
> section ci-dessous est conservée comme trace d'audit du statut de preuve (0 sorry, préservé
> dans la cible). Pour l'état courant, voir [§1. game_theory_lean](#1-game_theory_lean).

**Statut à la suppression** : COMPLET (0 sorry). `bondareva_shapley` prouvé intégralement — le
crux d'atteinte `hb_witness` de la direction retour a été clos par la PR #3954 via un argument
tranches compactes + Weierstrass, contournant le `ProperCone.hyperplane_separation` manquant de
Mathlib sans aucun axiome ajouté. Lignage : #3933 (cone kernel) → #3941 (bridge) → #3945
(decoding) → #3951 (`hb_strict`) → #3954 (attainment).

---

### 3. ~~social_choice_lean~~ — Absorbé (#6058)

> **⚑ Tombstone documentaire — home canonique déplacé.** Depuis la PR #6058 (EPIC #4365
Phase-4, 2026-07-11), les sept modules (Basic, Framework, Arrow, Sen, Voting,
MechanismDesign, SortedListCounting) ont été absorbés byte-identique dans
`game_theory_lean/SocialChoice/` (FR canonique + miroirs
`_en.lean` Pattern A #4980), puis **descendus le 2026-11-08** (#24183, T3, 21 renommages
R100) vers le lake autonome
[`SocialChoice/social_choice_core_lean/`](SocialChoice/social_choice_core_lean/). **Ce
répertoire n'est plus un lake** — la coquille technique
(`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`) a été retirée, puis la coquille
documentaire (`README`, `STATUS`, `LEAN_PREREQUISITES`) le 2026-12-14 (#24183, résidu T3),
après consolidation de ses trois documents dans leurs cibles : les théorèmes formalisés dans
le [README canonique du lake](SocialChoice/social_choice_core_lean/README.md) (section «
Théorèmes formalisés »), les différences de cadre et la mention de la coquille dans le
[README de `social_choice_lean_peters/`](SocialChoice/social_choice_lean_peters/README.md),
les trois parcours Lean dans le [curriculum](../../docs/curriculum/symbolic-formalization.md),
l'instantané historique (ex-`STATUS.md`) ci-dessous. La disposition par document de la preuve
de préservation (références de lignes) est consignée dans le
[fil de #24183](https://github.com/jsboige/CoursIA/issues/24183) : `NOTICE` → home
canonique (2026-11-02, #24193) ; `README` → choix de conception, sources et portage Lean
3→4 dans le README canonique ; `validate_lean_setup.py` → déjà conforme (accepte l'absence
du répertoire, refuse la résurrection du lakefile).

> Contenu du lake autonome (mesuré le 2026-11-26 : 10 FR + 9 `_en` + umbrella + 1 smoke) :
> Arrow (Geanakoplos 2005), paradoxe libéral de Sen, électeur médian / Split Cycle / clones,
> véracité Vickrey, AMD, cœur `PrefOrder`/`Profile`/`SWF`, et les témoins d'hypothèses de
> Gibbard-Satterthwaite (#26961). Sorry-baseline 0, gate d'axiomes `axiom-fail-on-sorry`.

**Statut (historique, préservé dans le home canonique)** : COMPLET, 0 sorry — impossibilité
d'Arrow (Geanakoplos 2005), paradoxe libéral de Sen, électeur médian / Split Cycle / clones,
véracité Vickrey + contre-exemple au premier prix (#1469). Build repris par
`.github/workflows/lean-ci-matrix.yml` (clé `socialchoicecore`) sur le lake autonome.

> **Instantané historique (ex-`STATUS.md`, figé à l'absorption de 2026-07-11)** : toolchain
> `leanprover/lean4:v4.31.0-rc1`, Mathlib `v4.30.0-rc2`, 0 sorry, dernier vérification
> 2026-05-26. Historique des commits :
>
> | Date | Changement | Commit |
> |------|-----------|--------|
> | 2026-01-31 | Port initial depuis asouther4/lean-social-choice | `1ce6a047` |
> | 2026-04-19 | Théorème d'impossibilité de Sen (0 sorry) | `28d3bb5e` |
> | 2026-04-28 | `Voting.lean` — concepts de Condorcet | `e45e6538` |
> | 2026-04-29 | Toolchain v4.28.0-rc1 → v4.29.1 | `c1b2cde1` |
> | 2026-05-26 | Toolchain v4.29.1 → v4.30.0-rc2 | — |
>
> L'état actif est tenu par le lake autonome
> [`social_choice_core_lean/`](SocialChoice/social_choice_core_lean/).

---

### 4. social_choice_lean_peters (sous `SocialChoice/` depuis #4362)

**Objectif** : projet de référence important DominikPeters/SocialChoiceLean comme dépendance Lake.

**Toolchain** : v4.32.1 (pin effectif ; **hors cible du parc** depuis #14773 — dependance amont `SocialChoiceLean` incompatible 4.33, cf. `SocialChoice/social_choice_lean_peters/README.md §Statut`) | **Dépendances** : Mathlib4 (`520045ab`), SocialChoiceLean `94a4c650` (revs effectives du `lake-manifest.json`)

| Fichier | sorry | Description |
|------|-------|-------------|
| `PetersTour.lean` + `PetersTour_en.lean` | 0 | Tour curaté des résultats formalisés de Peters (i18n #4980) |
| `ApprovalDefs.lean` + `_en` | 0 | socle de définitions du core d'approbation (Becker-Greger-Peters 2026, arXiv 2609.11912) : `ApprovalBallot`, `ApprovalProfile`, `Committee`, `Happiness`, `PaymentFunction` (plan #17988, tranche 1) |
| `ApprovalCore.lean` + `_en` | 0 | définition standard du core en élection de comité (coalition non vide) et lemmes d'identité `StrictlyImproves` / `InCore` (tranche 2) |
| `ApprovalPareto.lean` + `_en` | 0 | condition nécessaire — appartenir au core implique ne pas être dominé au sens de Pareto (tranche 3) |
| `ApprovalQuota.lean` + `_en` | 0 | quotas Hare `n/k` et Droop `n/(k+1)`, seuil de coalition `IsQuotaLarge` (forme stricte exposée à part, `droopThreshold`) |
| `ApprovalConsensus.lean` + `_en` | 0 | non-vacuité du core sur une famille de profils de consensus (`inCore_of_ballots_subset`) |
| `ApprovalPayment.lean` + `_en` | 0 | système de paiement conforme à la définition 3.2 du papier, et sens « certificat ⟹ core » du théorème 3.3 (`not_blocksCore_of_paymentCertificate`) |

**Compilation** : `lake build` — SUCCESS | **Tour de référence + cible de preuve** (core d'approbation, plan #17988)

**Contenu** : importe la bibliothèque de Peters (Gibbard-Satterthwaite, Duggan-Schwartz, 4 impossibilités de Condorcet, 15+ règles de vote avec vérification d'axiomes). Depuis le plan #17988, le lake porte aussi **six bibliothèques de preuve** (`ApprovalDefs`, `ApprovalCore`, `ApprovalPareto`, `ApprovalQuota`, `ApprovalConsensus`, `ApprovalPayment`) qui formalisent le core d'approbation de Becker-Greger-Peters 2026 — elles restaient hors carte jusqu'à la re-derivation du 2026-10-29 (#21765). Lake de support du notebook compagnon du tour SocialChoiceLean (prévu, pas encore créé).

**Relation avec `social_choice_lean` (absorbé)** : complémentaire, pas un doublon. Notre cadre historique utilisait un `PrefOrder` custom (nos preuves, désormais dans `SocialChoice/social_choice_core_lean/`) ; ce lake expose le `LinearOrder` de Peters (référence externe). Les deux sont conservés par complétude pédagogique.

---

### 5. ~~repeated_games_lean~~ — Absorbé (#6146)

> **⚑ Archive — home canonique déplacé.** Depuis la PR #6146 (EPIC #4365 Phase-4), les quatre
modules sources (`Stage`, `Discounting`, `GrimTrigger`, `Folk`) ont été absorbés
byte-identique dans `game_theory_lean/RepeatedGames/`, puis déplacés avec `ProgramGames` dans
[`Dynamics/dynamics_lean/RepeatedGames/`](Dynamics/dynamics_lean/RepeatedGames/) (#24183, §1 bis).
Ce répertoire est conservé comme **coquille archive** : `package`, `require mathlib`,
manifest et documentation restent présents, mais la `lean_lib` est neutralisée dans le
`lakefile.lean` (ses globs ne matchaient plus aucun fichier depuis le déménagement). Certification et
build repris par `dynamics_lean` (`.github/workflows/lean-ci-matrix.yml`, clé `dynamics`).

**Statut (historique, préservé dans le home canonique)** : `grim_trigger_sustains_iff`
(préserve un Nash parfait en sous-jeux ssi δ ≥ seuil) prouvé intégralement, 0 sorry. Le théorème
Folk (`folk_theorem_discounted`) a porté un sorry stretch, toléré au titre de #4880, jusqu'à sa
fermeture dans le home canonique (passe 40, #1453 ; §1 bis).

---

### 6. minimax_lean

**Objectif** : formaliser le cadre minimax des jeux à somme nulle à deux joueurs — bilinéarité des paiements, concavité, et application du minimax de Sion.

**Toolchain** : v4.33.0 | **Dépendances** : Mathlib4

| Fichier | sorry | Description |
|------|-------|-------------|
| `Minimax/ZeroSum.lean` (+ `_en`) | 0 | structure de paiement à somme nulle, bilinéarité (`payoff_add_in_x`, `smul`), `continuous_payoff` ; existence du point-selle dérivée du minimax de Sion de Mathlib |
| `Minimax/Concavity.lean` (+ `_en`) | 0 | lemmes de concavité alimentant l'application de Sion |
| `Minimax/SionApplication.lean` (+ `_en`) | 0 | application du minimax de Sion au point-selle en stratégies mixtes |

**Compilation** : `lake build Minimax` — SUCCESS | **COMPLET : 0 sorry**

**Faits clés** : bilinéarité et continuité des paiements prouvées 0 sorry ; **l'existence du point-selle** (`∃ mixed strategies, max_x min_y = min_y max_x`) est *dérivée* du théorème minimax de Sion de Mathlib — documentée et prouvée, **pas** laissée en `sorry`.

---

### 7. lean_game_defs

**Objectif** : définitions de types partagées pour la théorie des jeux (jeux sous forme normale, jeux bayésiens, jeux combinatoires, choix social, regret) — la couche fondation réutilisée par les notebooks GT Lean. Autonome (Lean core seul, zéro dépendance Mathlib).

**Toolchain** : v4.33.0 | **Dépendances** : Lean core (sans Mathlib)

| Fichier (FR + jumeau `_en`) | sorry | Description |
|---------------------------|-------|-------------|
| `LeanGameDefs/Basic.lean` | 0 | types fondamentaux NormalFormGame / FiniteGame / Game2x2 |
| `LeanGameDefs/Nash.lean` | 0 | équilibre de Nash, meilleure réponse, dominance stricte |
| `LeanGameDefs/Bayesian.lean` | 0 | types de jeux bayésiens |
| `LeanGameDefs/Combinatorial.lean` | 0 | types de jeux combinatoires, minimax |
| `LeanGameDefs/SocialChoice.lean` | 0 | primitives de choix social (`dictatorship_satisfies_pareto`, `dictatorship_satisfies_iia`) |
| `LeanGameDefs/Regret.lean` | 0 | définitions regret / CFR |

**Compilation** : `lake build LeanGameDefs` — SUCCESS (CI `lean-ci-matrix.yml`, clés `gamedefs` + `gamedefsext`) | **COMPLET : 0 sorry, sans Mathlib**

**Statut** : lake autonome depuis #2752 (`lakefile.toml`, `lean-toolchain` pinné v4.33.0, `lake-manifest.json`, CI dédiée). Couche de définitions infrastructurelle (2 théorèmes vérifiant les axiomes de dictature), support des notebooks GT Lean. `lean_game_defs_ext` (suivant) l'étend avec des preuves de design de mécanismes bayésiens.

---

### 8. lean_game_defs_ext

**Objectif** : jeux bayésiens & design de mécanismes — véracité Vickrey, équilibre bayésien de Nash, enchères, réputation, jeu fictif, regret. Extension thématique de `lean_game_defs`, sans dépendance de lake (l'ext vendore ses propres définitions), sans Mathlib.

**Séparation par design + condition de réveil** : la base (définitions introductives) et l'ext (preuve, vendore ses propres defs) restent **tenus séparés par design** ; leur seul nom commun, `externalRegret` (signatures distinctes Float/Int), est une **collision dormante** (aucun consommateur n'importe les deux). **Le premier carnet ou lake qui importera les deux lakes renomme d'abord `externalRegret` côté ext (`bayesianExternalRegret`)** — décision ai-01 2026-11-02 (c2756, mesure 0/242 Bayesian + 1/39 Regret, i.e. symboles de l'ext déjà présents dans la base : 0 sur 242 Bayesian, 1 sur 39 Regret — le seul `externalRegret`).

**Toolchain** : v4.35.0 | **Dépendances** : Lean core (sans Mathlib)

| Fichier (FR + jumeau `_en`) | sorry | Description |
|---------------------------|-------|-------------|
| `Bayesian/Types.lean` | 0 | définitions de types de jeux bayésiens |
| `Bayesian/BNE.lean` | 0 | cadre d'équilibre bayésien de Nash + raffinement |
| `Bayesian/Vickrey.lean` | 0 | théorème de véracité de Vickrey (enchère au second prix) |
| `Bayesian/Auction.lean` | 0 | mécanismes d'enchère |
| `Bayesian/Information.lean` + `InfoGames.lean` | 0 | structures d'information, jeux d'information |
| `Bayesian/Reputation.lean` | 0 | dynamique de réputation |
| `Bayesian/FictitiousPlay.lean` + `Regret.lean` | 0 | jeu fictif, minimisation du regret |
| `Bayesian/Max.lean` + `Sum.lean` | 0 | auxiliaires max/somme |
| `Bayesian/Examples.lean` | 0 | exemples résolus |

**Compilation** : `lake build` — SUCCESS | **COMPLET : 0 sorry, sans Mathlib**

**Statut** : véracité Vickrey (stratégie dominante de l'enchère au second prix = enchérir sincèrement) prouvée 0 sorry, sans Mathlib. Support du notebook compagnon Lean-11b BayesianGamesExt.

---

### 9. conway_cgt_lean

**Objectif** : tour de référence de la théorie combinatoire des jeux (nombres surréels, jeux partisans, nimbers) telle que formalisée dans [`vihdzp/combinatorial-games`](https://github.com/vihdzp/combinatorial-games), importée comme dépendance Lake. L'amont est le home actuel de la CGT en Lean après que les modules CGT de Mathlib (`SetTheory.Surreal`/`PGame`/`Game`/`Nimber`) ont été dépréciés (#28063, août 2025) puis retirés (#35550, février 2026). Référence : Conway, *On Numbers and Games* (2001).

**Toolchain** : v4.33.0-rc1 (suit le dépôt amont) | **Dépendances** : Mathlib4 + CombinatorialGames (Apache-2.0, `bb863d3d`)

| Fichier | sorry | Description |
|------|-------|-------------|
| `CGTTour.lean` + `CGTTour_en.lean` | 0 | tour de `IGame`/`Game` (pré-jeux concrets + quotient), `Surreal` (théorème de simplicité), `Nimber` (Sprague-Grundy), avec tableau comparatif Mathlib-vs-amont |

**Compilation** : `lake build CGTTour` — SUCCESS | **Tour de référence, 0 sorry**

**Statut** : tour de référence / pédagogique, pas une cible de preuve. Expose l'API amont via `#check` + docstrings plutôt que de prouver de nouveaux théorèmes CGT.

---

### 10. assignment_lean

**Objectif** : squelette de correction de l'algorithme d'affectation de Kuhn-Munkres (hongrois) — lake compagnon du notebook Coalitions-04-Munkres-Affectation-Python, hommage à James R. Munkres (1930-2026). Issue #12598 (1/3). Le primal (matrice de coûts, couplage parfait, valeur), le dual (potentiels, faisabilité, **dualité faible**), le certificat d'optimalité à écart nul, et les invariants structurels de l'algorithme (graphe d'égalité, **invariant de sortie**, **le serrage hongrois préserve la faisabilité duale**). Terminaison et complexité O(n³) volontairement hors scope.

**Toolchain** : v4.33.0 | **Dépendances** : Mathlib4

| Fichier (FR + jumeau `_en`) | sorry | Description |
|---------------------------|-------|-------------|
| `Assignment/Definitions.lean` | 0 | matrice de coûts, couplage parfait (permutation), valeur, optimalité (`value`, `IsOptimal`) |
| `Assignment/Duality.lean` | 0 | potentiels duaux `u`/`v`, faisabilité duale, **dualité faible** (`DualFeasible`, `dualValue`, `weak_duality`) |
| `Assignment/Optimality.lean` | 0 | certificat d'optimalité à écart nul + lemme d'arête d'égalité (`dualValue_eq_of_edges`, `optimality_of_zero_gap`) |
| `Assignment/KuhnMunkres.lean` | 0 | graphe d'égalité, **invariant de sortie**, le **serrage hongrois** préserve la faisabilité duale (`EqEdge`, `kuhn_munkres_correct`, `dualFeasible_tighten`) |
| `Assignment/*_en.lean` (×4) | 0 | jumeaux i18n (EPIC #4980) |

**Compilation** : `lake build Assignment Assignment_en` — SUCCESS (8665 jobs, cf PR #12614) | **COMPLET : 0 sorry** (distinct_code_sorry = 0)

**Théorèmes clés** : `weak_duality`, `dualValue_eq_of_edges`, `optimality_of_zero_gap`, `kuhn_munkres_correct`, `dualFeasible_tighten`.

**Statut** : COMPLET. Notebooks compagnons : GT-27 (implémentation Python + scipy SOTA) et GT-27b (compagnon natif `lean4-wsl` — `#check` des 10 déclarations + certificat `optimal_C3` prouvé au kernel, visibilité EPIC #11703).

---

### 11. asymmetric_information_lean

**Objectif** : formaliser les modèles fondateurs de l'asymétrie d'information — compagnon des notebooks GT-17. Epic #12844 (première livraison, portée bornée conforme à l'audit canonique c.475).

**Toolchain** : v4.35.0 | **Dépendances** : Lean core + `lean_game_defs_ext.Bayesian` (sans dépendance Mathlib)

| Fichier (FR + jumeau `_en`) | sorry | Description |
|---------------------------|-------|-------------|
| `AsymmetricInformation/Lemons.lean` | 0 | marché des lemons d'Akerlof (1970) — point fixe sur les régions de participation |
| `AsymmetricInformation/Signaling.lean` | 0 | signal éducatif de Spence (1973) |
| `AsymmetricInformation/Screening.lean` | 0 | sélection adverse Rothschild-Stiglitz (1976) |
| `AsymmetricInformation/MiyazakiWilson.lean` | 0 | subvention croisée anticipatoire Wilson (1977) / Miyazaki (1977) |
| `AsymmetricInformation/BayesianLink.lean` | 0 | pont non trivial vers `lean_game_defs_ext.Bayesian` |

**Compilation** : `lake build` — SUCCESS | **COMPLET : 0 code sorry** (2 touches naive = prose)

**Bornes explicites** (per README) : pas de théorème général d'existence/uniformité pour l'équilibre anticipatoire (Wilson-MWS) ; pas de clause auxiliaire en κ (Lemons) ; pas de subvention croisée en RS 1976 ; pas de jalon adossé à un `sorry` Mathlib — preuves sur Lean 4 core + `decide`/`omega`.

---

## Cibles de preuve restantes

| Priorité | Cible | Rép. | sorry | Faisabilité |
|----------|--------|-----|-------|-------------|
| P2 | non-vacuité du core d'approbation (BGP 2026, arXiv 2609.11912) | `SocialChoice/social_choice_lean_peters/ApprovalBGP2026.lean` (à créer) | 0 (fichier absent du lake) | Moyenne — les six tranches livrées (`ApprovalDefs` → `ApprovalPayment`) couvrent définitions, core, Pareto, quotas, non-vacuité sur profils de consensus et paiement ; la branche « caractérisation par systèmes de paiement » (théorème 3.3) est amorcée par `not_blocksCore_of_paymentCertificate` |

> **Note (2026-12-30)** : l'ancienne ligne P3 « `folk_theorem_discounted` / `folk_theorem_boundary`
> (stretch toléré) » est retirée : la cible est close (passe 40, #1453, §1 bis). Retirer une cible
> fermée évite un cycle BG-iter inutile sur un sorry qui n'existe plus (cf. lean-merge-discipline §2).
>
> **Note (correction G.9, 2026-08-26) :** l'ancienne ligne P1 « Basic.lean L309 hCore / Very Low
> (Hahn-Banach) » était stale (#3954 l'a close) ; l'ancien compte « 3 (Lattice) » pour
> `game_theory_lean` était stale aussi — `StableMarriage/Lattice.lean` est à 0 sorry
> (vérifié `count_code_sorry.py` : `distinct_code_sorry = 1`, localisé à `Folk.lean:127`).
> Retirer les cibles stale évite un cycle BG-iter inutile sur un sorry qui n'existe plus
> (cf. lean-merge-discipline §2).

## GO/NO-GO par projet (pour les cycles BG iter)

| Projet | Décision | Justification |
|---------|----------|-----------|
| game_theory_lean | COMPLET | 0 sorry. StableMarriage : anciens énoncés faux réfutés, `exists_isManOptimal` honnête prouvé ; Lattice fermé. A absorbé `stable_marriage_lean/` + `cooperative_games_lean/` + `social_choice_lean/` + `repeated_games_lean/` (EPIC #4365) ; porte en outre `Abstraction`, `StackelbergBilevel`, `CongestionGames` et `LegalLoophole` (0 sorry chacune). Les jeux répétés et les jeux de programmes en sont sortis vers `Dynamics/dynamics_lean` (#24183). |
| Dynamics/dynamics_lean | COMPLET | 0 sorry. `Folk.lean` : `folk_theorem_discounted` prouvé (passe 40 #1453). `Panel.lean` : 0 sorry (P3 prouvé, passe 36 #1453). `ProgramGames` : 0 sorry. |
| ~~cooperative_games_lean~~ | **Supprimé** (rm #6587) | Absorbé byte-identique dans `game_theory_lean/CooperativeGames/`. |
| SocialChoice/social_choice_core_lean | COMPLET | Lake autonome depuis #24183 T3 : 0 sorry (baseline 0 + gate d'axiomes), 10 FR + 9 `_en`, 129 théorèmes/lemmes sur les modules FR ; CI clé `socialchoicecore`. |
| ~~social_choice_lean~~ | **Absorbé** (#6058), descendu puis coquille retirée (#24183 T3 + résidu 2026-12-14) | → `SocialChoice/social_choice_core_lean/` ; docs consolidés (README canonique, README peters, curriculum, instantané historique en §3). |
| ~~repeated_games_lean~~ | **Absorbé** (#6146) | → `Dynamics/dynamics_lean/RepeatedGames/` ; coquille retirée du disque (#4362). |
| lean_game_defs / _ext | COMPLET | 0 sorry, sans Mathlib. |
| minimax_lean | COMPLET | 0 sorry ; application de Sion prouvée. |
| assignment_lean | COMPLET | 0 sorry (#12598). |
| asymmetric_information_lean | COMPLET | 0 code sorry (Epic #12844). |
| SocialChoice/social_choice_lean_peters | EN COURS | 0 sorry. Tour de Peters (référence, `94a4c650`, Mathlib `520045ab`, v4.32.1) **plus** six libs de preuve du core d'approbation BGP 2026 (`Approval*`, plan #17988) — ces dernières sont une cible de preuve, pas seulement une référence ; le théorème de non-vacuité du core reste à livrer (cf. §Cibles de preuve restantes). |
| conway_cgt_lean | N/A | Tour de référence (v4.33.0-rc1, suit l'amont). |

Les cibles de calibration Conway (Doomsday / FRACTRAN / Look-and-Say / Nim / Angel) vivent dans `SciencesCalcul/Informatique/Automata/conway_lean/` et sont toujours consommées par `agent_tests/prover/config.py` (co-évolution du harnais prover #1453).

---

## Documentation associée

- [docs/lean/sota-2026-analysis.md](../../docs/lean/sota-2026-analysis.md) — SOTA du proving Lean 4 automatisé
- [docs/lean/prover_iteration_history.md](../../docs/lean/prover_iteration_history.md) — Itérations prover F6-F11, B3
- [docs/lean/llm-endpoints.md](../../docs/lean/llm-endpoints.md) — Fournisseurs LLM pour le prover
- [docs/lean/coordinator-workflow.md](../../docs/lean/coordinator-workflow.md) — Workflow build coordinateur + BG iter
