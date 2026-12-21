# GameTheory.Lean (game_theory_lean)

Lake project multi-module Lean 4 qui regroupe les **preuves formelles de la
théorie des jeux** autour de deux piliers : le **mariage stable de
Gale-Shapley** et les **jeux coopératifs à utilité transférable** (valeur de
Shapley, cône de Bondareva-Shapley, décomposition de Möbius). Issu du
**regroupement EPIC #4365 « anti-prolifération GameTheory »** qui a ramené
six projets Lake distincts à **deux cibles** (game_theory_lean +
conway_cgt_lean), ce dépôt absorbe progressivement les modules
historiquement dispersés dans `social_choice_lean/`, `cooperative_games_lean/`,
`stable_marriage_lean/` (supprimé depuis) et `SocialChoice/social_choice_lean_peters/`
en un seul package multi-`lean_lib` aligné sur le modèle éprouvé de
`decision_theory_lean`.

## Comment lire ce README — du contre-exemple à la propriété générale

Commencez par écrire ce qu’il faudrait exhiber pour réfuter le résultat visé. Dans un appariement stable, ce serait une paire prête à quitter ses partenaires. Dans un partage appartenant au cœur, ce serait un groupe capable de se procurer davantage. Les deux objections se ressemblent, mais le second problème oblige à quantifier sur des ensembles de taille variable.

| Point d’entrée | Ce qu’on y apprend | Objet à suivre dans Lean |
|---|---|---|
| [Appariement stable](../SocialChoice/README.md) | Justifier l’absence de paire bloquante après une suite de propositions. | Préférences et partenaires |
| [Jeux coopératifs](../GameTheory-15b-Lean-CooperativeGames-Lean.ipynb) | Relier la contribution marginale d’un joueur à sa rémunération. | [Valeur de Shapley](CooperativeGames/Shapley.lean) |
| [Coopération entre programmes](../Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb) | Distinguer une action d’une preuve portant sur une action. | [FairBot](ProgramGames/FairBot.lean) |

## Statut

- **Type** : Projet Lake multi-module (multi `lean_lib`, racine agrégée)
- **Toolchain** : `leanprover/lean4:v4.33.0` (cf `lean-toolchain`)
- **Mathlib** : commit `db584cd6d46c` (cf `lake-manifest.json`)
- **Compte de `sorry`** : 2 (1 dans `RepeatedGames/Folk.lean` + son
  sibling `_en` ; théorème **STRETCH** `folk_theorem_discounted` — Folk
  theorem en jeux répétés actualisés, preuve Fudenberg-Maskin 1986 sur
  plusieurs pages, scaffold documenté comme stretch avec sorries comptés
  per l'Issue [#4880](https://github.com/jsboige/CoursIA/issues/4880) ;
  placeholder pour le harnais BG prover, pas un oubli). Les énoncés
  contrefactuels qui occupaient auparavant `StableMarriage/Lattice`
  (`man_optimality_key_step`, `doctor_optimal_eq_top`) ont été **retirés** :
  ils étaient FAUX tels qu'énoncés et sont réfutés par
  `NoCrossCounterexample` (carré latin 3×3, cf `StableMarriage/Lattice.lean`
  bloc « Man-optimalité, version honnête »). `Lattice` est désormais
  sorry-free.
- **Lignes** : voir catalogue (FR + EN confondus, modules frères, hors `lakefile.lean`)
- **CI** : `lean-social-choice.yml` ne build PAS ce projet (cf
  [lean-merge-discipline.md](../../../.claude/rules/lean-merge-discipline.md) — seul
  `lake build <module>` local fait foi)
- **Compilation locale** : `lake build` SUCCESS documenté dans les PRs
  c.299–c.308 (8 500 jobs olean au dernier passage Shapley FR+EN, PR #5940)

## Pourquoi ce Lake existe

Le track Lean de GameTheory accueillait six projets Lake avant le regroupement :
`social_choice_lean/`, `SocialChoice/social_choice_lean_peters/`,
`cooperative_games_lean/`, `stable_marriage_lean/`, `repeated_games_lean/`,
`minimax_lean/`. Cette prolifération entraînait trois pathologies :

1. **Pin toolchain divergent** — chaque projet pinnait sa propre version
   Mathlib (rc1, rc2, stable), créant des **îlots de non-interopérabilité**.
   `lake build` d'un projet ne réutilisait pas les `.olean` d'un voisin.
2. **Duplication structurelle** — `lakefile.lean`, `lean-toolchain`,
   `lake-manifest.json`, scripts CI quasi-identiques copiés-collés.
3. **Charge cognitive** — choisir où ouvrir une nouvelle preuve (mariage
   stable ? jeu coopératif ? jeu répété ?) obligeait à comparer six
   `lakefile.lean` pour trouver la bonne combinaison de dépendances.

`game_theory_lean/` est la **cible de regroupement** qui résout ces trois
points : un seul `lakefile.lean`, une seule toolchain, un seul
`lake-manifest.json`, et des `lean_lib` distincts qui cohabitent comme modules
siblings sans coupler leurs preuves ni leurs imports Mathlib — quatre à
l'issue de c.308 (`StableMarriage` + `CooperativeGames` + `SocialChoice` +
`RepeatedGames`), neuf au 2026-11-26. Le squelette a été posé en c.299
(PR #5902) puis rempli incrémentalement c.300–c.308 (PRs #5904 → #5940 +
suppression du doublon `stable_marriage_lean/` via PR #5971). `SocialChoice` en
est ressorti le 2026-11-08 (#24183, T3) vers le lake autonome
[`SocialChoice/social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/),
la doctrine R1 voulant que le site d'un lake suive les carnets qui l'utilisent.

## Architecture multi-lib

L'extrait ci-dessous est l'état du `lakefile.lean` à l'issue de c.308, conservé
comme histoire : `SocialChoice` n'y est plus déclaré depuis sa descente
(#24183, T3), et le lakefile courant fait foi.

```
package «game_theory_lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, true⟩
  ]
  require mathlib from git
    "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

  @[default_target]
  lean_lib StableMarriage where
    globs := #[`StableMarriage.*]      -- auto-découverte siblings _en

  @[default_target]
  lean_lib CooperativeGames where
    globs := #[`CooperativeGames.*]    -- auto-découverte siblings _en

  @[default_target]
  lean_lib SocialChoice where
    globs := #[`SocialChoice.*]        -- auto-découverte siblings _en (absorbé c.300, PR #6058)

  @[default_target]
  lean_lib RepeatedGames where
    globs := #[`RepeatedGames.*]       -- auto-découverte siblings _en (absorbé c.371 depuis repeated_games_lean)
```

Le pattern Lake retenu est celui de `decision_theory_lean/` : plusieurs
`lean_lib` cohabitent comme **points d'entrée indépendants** vers Mathlib,
sans coupler les graphes d'imports. Chaque `lean_lib` racine
(`StableMarriage.lean` / `CooperativeGames.lean` / `RepeatedGames.lean`, le
tout ré-importé par l'agrégateur `GameTheory.lean` ; le lake autonome suit le
même pattern avec `SocialChoice.lean`) sert d'**agrégateur** qui re-importe ses
sous-modules FR ; les siblings `_en.lean` restent accessibles via
`import <Module>.<SousModule>_en` direct.

## Convention i18n (EPIC #4980)

Chaque sous-module est livré en **siblings FR + EN** distincts, avec
namespace suffixé (`StableMarriage` ↔ `StableMarriage_en`, etc.) pour
éviter les collisions de noms au top-level (notamment l'`abbrev Coalition`
de `CooperativeGames.Basic` qui existe en FR et en EN — voir
[code-style.md](../../../.claude/rules/code-style.md) §Lean i18n). Le pattern
`globs := #[<Lib>.*]` du `lakefile.lean` garantit que la CI **découvre
automatiquement** les deux langues à chaque build, et la **drift-detection**
signale toute divergence FR/EN.

## Modules

### `StableMarriage` — Mariage stable (Gale-Shapley)

Cinq sous-modules FR + leurs siblings EN, absorbés depuis l'ancien
`stable_marriage_lean/` (supprimé via PR #5971, contenu intégralement
préservé ici — anti-régression 4 étapes respectée).

| Sous-module | Lignes (voir catalogue) | Sorries (FR / EN) | Contenu |
|-------------|------------------|------------------|---------|
| [`StableMarriage.Definitions`](StableMarriage/Definitions.lean) | (catalogue) | 0 / 0 | `PrefProfile`, `Matching`, `IsStable`, ordre `ManLE` |
| [`StableMarriage.GSState`](StableMarriage/GSState.lean) | (catalogue) | 0 / 0 | État de l'algorithme Gale-Shapley, file d'hommes libres, propositions |
| [`StableMarriage.Lemmas`](StableMarriage/Lemmas.lean) | (catalogue) | 0 / 0 | Lemmes intermédiaires (44 lemmes, 0 sorry) |
| [`StableMarriage.Lattice`](StableMarriage/Lattice.lean) | (catalogue) | 0 / 0 | Treillis des mariages (join/meet), optimalité homme/femme ; les énoncés contrefactuels `man_optimality_key_step` et `doctor_optimal_eq_top` ont été **retirés et réfutés** (`NoCrossCounterexample.*_is_false`, carré latin 3×3), Lattice est sorry-free |
| [`StableMarriage.GaleShapley`](StableMarriage/GaleShapley.lean) | (catalogue) | 0 / 0 | Terminaison, stabilité, optimalité homme, existence d'un stable |

**Théorèmes clés** (`namespace StableMarriage`) :

- `gale_shapley_terminates` — l'algorithme se termine en temps fini
- `gale_shapley_produces_matching` — le résultat est un appariement
- `gale_shapley_stable` — l'appariement retourné est stable (pas de
  paire bloquante)
- `gale_shapley_man_optimal` — optimalité côté hommes (chaque homme
  obtient sa meilleure partenaire stable)
- `stable_matching_exists` — il existe toujours au moins un appariement
  stable (corollaire de la terminaison + stabilité)
- `gale_shapley_woman_pessimal` — symétriquement, pessimalité côté femmes
- `join_isStable` / `meet_isStable` — la borne supérieure / inférieure
  dans le treillis des mariages préserve la stabilité
- `man_optimality_key_step_is_false` — l'**énoncé contrefactuel**
  documenté qui démontre pourquoi une approche intuitive échoue

#### Chemin de découverte (traces prover)

Ces preuves ne sont pas sorties d'un coup : le harnais prover du dépôt
(`MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/prover/`) conserve le
chemin — objectifs résiduels (`partial_progress`), motifs d'échec
(`failure_patterns`), tentatives infructueuses (`failed_approaches`,
245 entrées dont une trentaine pour le mariage stable) — et `StableMarriage`
en est l'illustration la plus complète.

- **Un verdict d'intractabilité qui a cadré la solution.** Avant le port de
  l'algorithme, le prover a marqué `gale_shapley_stable`,
  `gale_shapley_man_optimal` et `gale_shapley_woman_pessimal`
  `INTRACTABLE_UNTIL_GS_IMPL` : les tentatives stagnaient de façon
  **reproductible** (138 s sur l'énoncé de stabilité, 83 s sur l'optimalité
  homme), et le diagnostic nommait la seule condition déblocante — le port
  complet de l'algorithme (volume catalogué de lemmes), livré par #997. Les
  trois théorèmes ci-dessus sont le produit direct de cette condition
  diagnostiquée.
- **Un résiduel fermé par l'indice conservé.** `gsChooseMax_maximal` est
  resté en `partial_progress` avec un objectif résiduel explicite (la
  stricte inégalité de maximalité sous l'ordre personnalisé `gsMenPrefLE`)
  et un indice de fermeture : `Nat.lt_trichotomy` sur la préférence `Nat`
  sous-jacente. La preuve actuelle matérialise exactement cet indice, et
  évite le piège tracé par ailleurs : `Finset.exists_maximal` ne fournit
  qu'une maximalité **conditionnelle**, pas absolue.

Le tableau ci-dessus conserve le même genre d'enseignement pour `Lattice`
(énoncés contrefactuels réfutés, non des preuves abandonnées) — mais par
documentation directe, les traces prover ne couvrant pas ce module.

### `CooperativeGames` — Jeux coopératifs à utilité transférable

Trois sous-modules FR + leurs siblings EN, absorbés depuis l'ancien
`cooperative_games_lean/` et progressivement complétés.

| Sous-module | Lignes (voir catalogue) | Sorries (FR / EN) | Contenu |
|-------------|------------------|------------------|---------|
| [`CooperativeGames.Basic`](CooperativeGames/Basic.lean) | (catalogue) | 0 / 0 | `Coalition = Finset N`, `TUGame`, unanimity/majority games, `BondedWeights`, **théorème de Bondareva-Shapley** (forward) |
| [`CooperativeGames.ConeKernel`](CooperativeGames/ConeKernel.lean) | (catalogue) | 0 / 0 | `BondarevaCone.augCone`, séparateur, **Bondareva-Shapley bidirectionnel** (forward + backward), `marginalVector_mem_core`, `convex_core_nonempty` |
| [`CooperativeGames.Shapley`](CooperativeGames/Shapley.lean) | (catalogue) | 0 / 0 | `Solution`, **les quatre axiomes de Shapley** (efficience, symétrie, joueur nul, additivité), unicité, `mobius_decomposition`, `shapley_smulGame`, `shapley_addGames` |

**Ouvrages-ancrage du cluster** :

- L.S. Shapley, *A Value for N-Person Games* (1953) — papier original de
  la valeur de Shapley et des quatre axiomes d'unicité.
- O. Bondareva (1963) ; L.S. Shapley (1967) — papiers originaux du
  théorème fondateur du nom commun Bondareva-Shapley.
- Maschler, Solan & Zamir, *Game Theory*, Cambridge UP, 2013 — **traité
  canonique** du cluster (ancrage demandé par #19275). Ch. 15 *The
  Shapley Value* et ch. 17 *The Core* sont les chapitres centraux pour
  cette lake. **Ancrages à confirmer** sur l'ouvrage, le PDF n'étant
  pas acquis sur la machine worker.

**Théorèmes clés** (`namespaces Solution`, `ShapleyValue`, `Mobius`,
`BondarevaCone`) :

- `bondareva_shapley_forward` — un jeu **balancé** (toute pondération
  positive satisfait `∑ w_S v(S) ≤ v(N)`) appartient au cœur
- `bondareva_shapley_backward` — réciproque : tout jeu du cœur est
  équilibré
- `bondareva_shapley` — **équivalence** (théorème fondateur de
  Bondareva-Shapley, 1963)
- `marginalVector_mem_core` — le vecteur de contributions marginales est
  dans le cœur
- `convex_core_nonempty` — le cœur est non-vide pour tout jeu équilibré
- `superadditive_empty_nonneg` /
  `superadditive_grand_coalition_nonneg_of_nonneg_singletons` —
  conditions de super-additivité
- `conicHull_linearIndependent_isClosed` /
  `finGenCone_isClosed` — clôture du cône enveloppe conique en
  dimension finie
- `mem_cone_iff_exists_li_subset` /
  `augCone_mem_iff` — caractérisations d'appartenance au cône
- `shapley_null_player` — joueur nul reçoit 0
- `shapley_efficient` — `∑_i φ(G)(i) = G.v(𝕌)` (partage le surplus total)
- `shapley_symmetric` — joueurs symétriques reçoivent la même valeur
- `shapley_unanimity` — pour le jeu d'unanimité, φ(T)(i) = 1 si i ∈ T
  sinon 0
- `shapley_additive` — φ(G + H) = φ(G) + φ(H) (linéarité)
- `mobius_decomposition` — `G.v(S) = ∑_{T⊆S} m_G(T)` (décomposition de
  Möbius via la fonction de Möbius du lattice booléen)
- `shapley_smulGame` / `shapley_addGames` — homogénéité et additivité
  étendues

## Approfondissements — retrouver la dépendance décisive

Dans les jeux coopératifs, reprenez le même joueur et faites-le entrer en premier puis en dernier dans une coalition. Écrivez les deux contributions. Pour obtenir une valeur qui ne privilégie aucun ordre, il faut préciser sur quoi porte la moyenne. Suivez cette opération dans le module de Shapley et cherchez à quel moment le raisonnement utilise la finitude. Revenez ensuite aux exemples d’affectation du cours. Une répartition peut satisfaire un critère d’équité et rester contestée par un groupe. Les énoncés sur la valeur et ceux sur le cœur répondent à deux questions distinctes.

## Théorème de Bondareva-Shapley — chemin de preuve

`CooperativeGames.Basic` énonce le théorème et prouve la direction
`forward`. La **preuve complète** (`bondareva_shapley_forward` +
`bondareva_shapley_backward` = `bondareva_shapley`) vit dans
`CooperativeGames.ConeKernel` où la machinerie `BondarevaCone.augCone`
(cône augmenté) + le **séparateur** (`separatingFunctional_none_neg`)
sont introduits.

## Quatre axiomes de Shapley — formalisation

La caractérisation axiomatique (Shapley, 1953) identifie **l'unique**
solution qui satisfait simultanément les quatre axiomes :

| Axiome | Énoncé | Théorème |
|--------|--------|----------|
| **Efficience** | `∑_i φ(G)(i) = G.v(𝕌)` | `shapley_efficient` |
| **Symétrie** | Si i et j symétriques dans G, alors `φ(G)(i) = φ(G)(j)` | `shapley_symmetric` |
| **Joueur nul** | Si G(i) = G(i∪{j}) pour tout S ⊄ {j}, alors `φ(G)(j) = 0` | `shapley_null_player` |
| **Additivité** | `φ(G+H)(i) = φ(G)(i) + φ(H)(i)` | `shapley_additive` |

Le **théorème de Shapley** (caractérisation) et les lemmes associés
(unanimité, linéarité par rapport au jeu) sont dans
`CooperativeGames/Shapley.lean` (namespaces `Solution`, `ShapleyValue`,
`Mobius`). La décomposition de Möbius (`mobius_decomposition`) relie
la valeur de Shapley à l'inversion sur le treillis booléen des
coalitions, et donne une formule close :
`φ(G)(i) = ∑_{S ⊆ N\{i}} |S|! (n-|S|-1)! / n! · [G(S∪{i}) - G(S)]`.

## Build

```bash
# Compilation incrémentale (cible par défaut : les deux libs)
cd MyIA.AI.Notebooks/GameTheory/game_theory_lean
lake build

# Ciblé : ne compiler qu'un des deux modules
lake build StableMarriage
lake build CooperativeGames

# Vérifier l'état sorry actuel (Lattice est sorry-free : 0 sorry de tactique)
# NB : `grep -c '\bsorry\b'` brut renvoie 3 par fichier car le mot apparaît
# dans des commentaires de prose (historique des tentatives de preuve) ;
# le compte canonique (strip_comments de scripts/lean/check_i18n_siblings.py) = 0.

# Cache Mathlib (premier build, ~40s ; incrémental ensuite ~13s)
lake exe cache get
```

Le cache Mathlib est partagé au niveau du dépôt (via `lake exe cache get`)
pour éviter de retélécharger `~3 GB` à chaque incrément.

> **Cold build modality (§1, See #6140).** Un `lake -R build` cold sur
> `lean.exe` Windows-native peut crasher sur `StableMarriage.GSState`
> (`0xC0000409` `STATUS_STACK_BUFFER_OVERRUN`). Diagnostic firsthand : ce
> n'est **pas** une régression de preuve (le fichier ne contient aucun
> `sorry`/`decide`/`native_decide`, le sibling `_en` à la logique byte-identique
> build OK, et la CI Linux est verte) — c'est un flake d'élaboration proche du
> plafond de stack Windows (1 MB par défaut), via le bloc local `letI`/`haveI
> IsTrans` répété 3× dans `gsChooseMax`.
>
> Deux mitigations complémentaires : **(structurel)** la PR #6149 (po-2023)
> extrait la preuve `IsTrans` 3× dupliquée en un seul lemme top-level
> `gsMenPref_trans` (byte-identité anti-§D, +40/−49), réduisant la profondeur
> d'élaboration de 3× à 1× ; **(modality)** pour le cold build §1 pré-merge
> ([lean-merge-discipline](../../../.claude/rules/lean-merge-discipline.md)),
> utiliser **WSL** (stack Linux 8 MB par défaut), comme `learning_theory_lean`
> et `knot_lean`. La CI Linux reste autoritaire côté correction.

## Relation aux autres projets Lean de GameTheory

| Projet | Statut | Raison de la séparation |
|--------|--------|-------------------------|
| [`conway_cgt_lean/`](../conway_cgt_lean/) | Lake séparé (vihdzp/combinatorial-games) | Théorie des jeux combinatoires (PGame, surréels, nimbers) — Mathlib-only via `SetTheory.PGame` |
| `social_choice_lean/` | **Absorbé** (PR #6058 mergée), coquille retirée le 2026-12-14 (#24183, résidu T3) | Contenu (Arrow / Sen / Voting, FR + EN) déplacé sous `game_theory_lean/SocialChoice/` (PR #6058), puis descendu vers le lake autonome [`SocialChoice/social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/) (#24183, T3) ; ses trois documents ont été consolidés dans leurs cibles (README canonique, README peters, curriculum, instantané dans [LEAN_INVENTORY §3](../LEAN_INVENTORY.md)) |
| [`SocialChoice/social_choice_lean_peters/`](../SocialChoice/social_choice_lean_peters/) | Lake séparé (pinné commit `94a4c650` Peters) | Gibbard-Satterthwaite, Duggan-Schwartz — divergence de rev ; convergence Mathlib v4.32.1 acquise (#12134) |
| `cooperative_games_lean/` | **Supprimé** (rm #6587, absorbé dans `game_theory_lean/CooperativeGames/`) | contenu (Basic / ConeKernel / Shapley, FR + EN) préservé byte-identique sous `CooperativeGames/` |
| `stable_marriage_lean/` | **Supprimé** (c.305 finalisation + PR #5971 doublon) | — |
| [`lean_game_defs/`](../lean_game_defs/) | Couche introductive (pas un Lake) | fichiers `.lean` de **référence** pour copier-coller dans les notebooks d'enseignement ; 0 sorries, Mathlib-free |
| [`decision_theory_lean/`](../../Probas/DecisionTheory/decision_theory_lean/) | Modèle architectural | `lean_lib Gittins`/`Utility`/`Coherence` cohabitent comme libs distinctes du même package — **modèle** suivi ici |

## Voir aussi

- [`GameTheory/README.md`](../README.md) — vue d'ensemble du track
  GameTheory (OpenSpiel + Lean)
- [`SocialChoice/social_choice_core_lean/README.md`](../SocialChoice/social_choice_core_lean/README.md) —
  le lake autonome du choix social (Arrow / Sen / électeur médian), home canonique depuis #24183 T3
- [`lean_game_defs/README.md`](../lean_game_defs/README.md) — la couche
  introductive (pas un Lake, juste des définitions à copier-coller)
- [`scripts/README.md`](../scripts/README.md) — configuration du kernel
  Lean 4 WSL
- [`.claude/rules/lean-merge-discipline.md`](../../../.claude/rules/lean-merge-discipline.md) —
  règle **HARD** : `lake build SUCCESS` local avant merge + BG iter
  systématique post-PR/msg po-2026
- [`.claude/rules/anti-regression.md`](../../../.claude/rules/anti-regression.md) —
  protocoles anti-régression Lean (incidents fondateurs : 2026-04-24
  Arrow.lean 9 preuves → sorry)
- [`docs/lean/`](../../../docs/lean/) — itérations prover, diagnostic
  intractable, LLM endpoints
- EPIC **#4365** — anti-prolifération GameTheory (6 → 2 cibles)
- EPIC **#4980** — convention i18n FR/EN sibling pair pour lakes
  destinés à publication
- PRs de remplissage : #5902 (skeleton), #5904 (Definitions ±_en),
  #5905 (GSState ±_en), #5910 (Lemmas ±_en), #5911 (Lattice ±_en),
  #5913 (GaleShapley ±_en), #5924 (Basic + ConeKernel ±_en), #5931
  (Shapley FR), #5940 (Shapley EN), #5971 (suppression doublon
  `stable_marriage_lean/`)

## Conclusion

`game_theory_lean/` est la **cible de regroupement** du track Lean de
GameTheory (EPIC #4365) : un seul projet Lake multi-`lean_lib` qui
absorbe les preuves formelles de **mariage stable** (Gale-Shapley,
treillis des mariages, optimalité), de **jeux coopératifs** (valeur
de Shapley, cône de Bondareva-Shapley, décomposition de Möbius), de
**choix social** (Arrow, Sen, vote, Vickrey) et de **jeux répétés**
(folk theorem, grim trigger, actualisation), avec une vingtaine de
sous-modules totalisant un volume catalogué, **2 sorries** (théorème
**STRETCH** `folk_theorem_discounted` dans `RepeatedGames/Folk` + son
sibling `_en`, Issue [#4880](https://github.com/jsboige/CoursIA/issues/4880) ;
les anciens énoncés contrefactuels de `StableMarriage.Lattice` ont été
retirés car réfutés par `NoCrossCounterexample`), et **convention i18n
FR/EN sibling pair** (EPIC #4980). Le pattern Lake multi-lib retenu est
calqué sur `decision_theory_lean/` (modèle éprouvé c.299–c.308), avec
**quatre `lean_lib` distincts** à l'issue de c.308 (`StableMarriage` +
`CooperativeGames` + `SocialChoice` + `RepeatedGames`) — `SocialChoice` a
depuis rejoint son lake autonome — qui cohabitent sans coupler leurs
imports Mathlib.
**État actuel** : squelette posé en c.299, remplissage incrémental c.300
→ c.308, doublon `stable_marriage_lean/` supprimé via PR #5971,
`social_choice_lean/` absorbé sous `SocialChoice/` via PR #6058,
`repeated_games_lean/` absorbé sous `RepeatedGames/` (c.371) ; l'absorption
restante (`SocialChoice/social_choice_lean_peters/`) reste une **PR dédiée** trackée
séparément et pinnée sur la convergence v4.32.1 de Mathlib (acquise, #12134).

### Ce qu'il couvre

- **Mariage stable** : terminaison, stabilité, optimalité homme /
  pessimalité femme de l'algorithme de Gale-Shapley, structure de
  treillis sur l'ensemble des mariages.
- **Jeux coopératifs T.U.** : théorème de Bondareva-Shapley
  (équivalence entre cœur non-vide et balanced), valeur de Shapley
  (caractérisation axiomatique, décomposition de Möbius, formule
  close).
- **Cône augmenté** : `BondarevaCone.augCone` et son séparateur,
  clôture du cône enveloppe conique en dimension finie.
- **Jeux répétés actualisés** : paiement actualisé d'une trajectoire
  arbitraire (`discountedPayoff`), périodicité des stages, et **lemme
  d'Abel périodique** — forme close du paiement normalisé
  (`discountedPayoff_periodic_eq`) et convergence vers la moyenne de temps
  quand `δ → 1⁻` (`discountedPayoff_periodic_tendsto_timeAverage`),
  socle de la jambe « moyenne » du théorème de Folk (fil #15655).
  Trigger de Grim, et témoin de réfutation `folkCounterexample` de l'énoncé
  non normalisé. Le théorème **STRETCH** `folk_theorem_discounted` reste
  `sorry` (cf. « Statut »).

### Pourquoi il existe

Résorber la **prolifération de Lakes** GameTheory (six projets séparés
avec des toolchains Mathlib divergentes), unifier le build et la CI,
faciliter l'**ajout incrémental** de nouveaux modules par absorption
(`absorb <Nom>.lean`), et fournir une **vitrine FR + EN sibling pair**
pour publication. Modèle : `decision_theory_lean/` (multi-lib cohabitante
sans couplage d'imports Mathlib).

### Où aller ensuite

- **Déjà absorbé** : `social_choice_lean/` → `SocialChoice/` (PR #6058,
  mergée). **Modules restant à absorber** : `SocialChoice/social_choice_lean_peters/`
  (convergence Mathlib v4.32.1 acquise #12134, blocage levé), `repeated_games_lean/`,
  `minimax_lean/` — chacun fait l'objet d'une **PR dédiée** suivant le
  même protocole anti-régression 4 étapes que les PRs c.299–c.308.
- **Couche introductive** : [`lean_game_defs/`](../lean_game_defs/) pour
  les notebooks d'enseignement (définitions copier-coller, 0 sorries,
  Mathlib-free).
- **CGT** : [`conway_cgt_lean/`](../conway_cgt_lean/) pour la théorie
  des jeux combinatoires (PGame, surréels, nimbers via Mathlib).
- **Configuration du kernel Lean** : [`scripts/README.md`](../scripts/README.md)
  et [`.claude/rules/wsl-kernels.md`](../../../.claude/rules/wsl-kernels.md).