# conway_cgt_lean — Visite de vihdzp/combinatorial-games

Une **visite guidée** (basée sur `#check`) de la théorie des jeux combinatoires
formalisée dans
[`vihdzp/combinatorial-games`](https://github.com/vihdzp/combinatorial-games),
importée comme dépendance Lake — nombres surréels, nimbers et jeux combinatoires
généraux. Ce n'est **pas** une formalisation originale : elle présente et exhibe
les résultats amont, qui constituent le foyer actuel de la TJC dans l'écosystème
Lean après le retrait des modules CGT de Mathlib.

Référence : Conway, J.H. — *On Numbers and Games* (2001).

## Comment lire ce README — décrire un jeu par ses options

Sur un tas d’une seule allumette, chaque joueur peut la prendre et laisser une position sans coup possible. Dessinez cette position terminale, puis les options qui y conduisent. Dans un jeu partisan, les coups accessibles à gauche et à droite peuvent être différents. Séparer ces deux ensembles permet de décrire des jeux dont les joueurs n’ont pas les mêmes droits.

La bibliothèque Lean visitée ici donne un langage à ce dessin récursif. Relevez les types que renvoie `#check` avant de lire les lois de composition. Une position, sa valeur dans une théorie d’équivalence et un nombre surréel ne sont pas automatiquement interchangeables.

## Statut

- **Toolchain** : `leanprover/lean4:v4.33.0-rc1` (suit le dépôt amont — dernière révision de sa fenêtre 4.33, #14773 Phase 5)
- **Sorry** : **0** — le fichier est une visite de `#check` et de docstrings, aucune preuve
- **Build** : `lake build CGTTour` (dépend de Mathlib4 + CombinatorialGames)
- **Dépendances** :
  - **Mathlib4** (dernière)
  - **[CombinatorialGames](https://github.com/vihdzp/combinatorial-games)** (Apache-2.0) — Violeta Hernandez Palacios
- **Couverture i18n (EPIC #4980)** : la visite existe en paire FR/EN — `CGTTour.lean` (canonical,
  cible de la PR pilote #1 de l'inventaire I18N Lean, tranche 2) + `CGTTour_en.lean` (sibling
  Pattern A, namespace `_en`). La documentation est bilingue : `README.md` (FR canonique) +
  `README.en.md` (mirror). Convention Option A ratifiée 2026-07-04 (cf `code-style.md` §Lean i18n).

## Pourquoi ce dépôt existe — retrait de la TJC de Mathlib

Le dépôt amont a **remplacé les modules CGT de Mathlib**
(`SetTheory.Surreal`, `SetTheory.PGame`, `SetTheory.Game`, `SetTheory.Nimber`),
dépréciés dans la PR Mathlib [#28063](https://github.com/leanprover-community/mathlib4/pull/28063)
(août 2025) et **retirés dans la PR [#35550](https://github.com/leanprover-community/mathlib4/pull/35550)**
(février 2026). L'autrice amont (vihdzp) est la même personne qui maintenait le
code CGT de Mathlib. Cette visite oriente les apprenants vers le lieu où vit
désormais la TJC.

*La migration qui motive ce dépôt — des modules CGT de Mathlib vers le dépôt amont :*

```mermaid
flowchart LR
    M["<b>Mathlib (retiré)</b><br/><i>SetTheory.Surreal / PGame /<br/>Game / Nimber</i><br/>(modules CGT)"]
    D["<b>#28063</b><br/>dépréciation<br/>(août 2025)"]
    R["<b>#35550</b><br/>retrait<br/>(février 2026)"]
    U["<b>vihdzp/combinatorial-games</b><br/><i>nouveau foyer de la TJC</i><br/>même autrice · Apache-2.0<br/>(modules amont)"]
    T["<b>conway_cgt_lean</b><br/><i>visite #check · 0 sorry</i><br/>dépendance Lake<br/>(non vendorisée)"]
    M --> D --> R -.->|"remplacé par"| U -->|"expose via #check"| T
```

## Ce que la visite couvre

Le fichier importe les modules amont et exhibe leurs résultats clés :

*La hiérarchie de types de la visite — du pré-jeu concret `IGame` aux deux destinations `Surreal` (jeux numériques) et `Nimber` (jeux impartiaux) :*

```mermaid
flowchart TD
    IG["<b>IGame</b><br/><i>pré-jeu concret</i><br/>left / right : Set IGame"]
    G["<b>Game</b><br/><i>quotient par ≈</i><br/>Antisymmetrization IGame (· ≤ ·)<br/>AddCommGroupWithOne · PartialOrder"]
    S["<b>Surreal</b><br/><i>jeux numériques quotientés</i><br/>LinearOrder · CommRing<br/>= corps ordonné complet"]
    N["<b>Nimber</b><br/><i>ordinaux, arithmétique de nim</i><br/>add_def (mex) · Field caractéristique 2"]
    IG -->|"Game.mk"| G
    G -->|"Surreal.mk (Numeric)"| S
    G -.->|"jeux impartiaux<br/>Sprague-Grundy"| N
    S --- SIM["<b>théorème de simplicité</b><br/><i>equiv_of_forall_not_fits</i><br/>outil de calcul des valeurs"]
    S -.->|"Dyadic.toIGame<br/>NatOrdinal.toSurreal"| EMB["plongements<br/>dyadique + ordinal"]
```

### 1. Jeux combinatoires
- **`IGame`** (pré-jeux) : représentation concrète par ensembles d'options
  gauche/droite (`left`/`right : Set IGame`) — on peut inspecter chaque coup.
- **`Game`** (jeux à équivalence `≈` près) : le quotient
  `Antisymmetrization IGame (· ≤ ·)`, un `OrderedAddCommGroup`.
- Anniversaire (birthday), forme canonique, joueur.

### 2. Nombres surréels
- **`Surreal`** : jeux numériques quotientés par équivalence — un **`LinearOrder`**,
  un corps ordonné complet contenant tout corps ordonné comme sous-corps.
- **Théorème de simplicité** (`IGame.Fits.equiv_of_forall_not_fits`) : l'outil clé
  pour calculer les valeurs surréelles.
- Arithmétique de corps complète : addition (depuis `Game`), multiplication, division.
- **Plongement dyadique** (`Dyadic.toIGame`) — surréels dyadiques = anniversaire fini.
- **Plongement ordinal** (`NatOrdinal.toSurreal`).

### 3. Nimbers
- **`Nimber`** : ordinaux avec l'arithmétique de nim ; issus des jeux impartiaux via
  le **théorème de Sprague-Grundy** (tout jeu impartial ≈ un jeu de nim).
- **Addition de nim** par minimum-exclu (`Nimber.add_def`).
- **Corps de caractéristique 2** (`Field Nimber`) — chaque élément est son propre
  opposé additif. Objectif long terme : prouver les nimbers algébriquement clos.

### Mathlib vs amont (tableau comparatif dans le fichier)

| Aspect | Mathlib (retiré) | combinatorial-games (actuel) |
|--------|------------------|------------------------------|
| Jeux | `PGame` (basique) | `IGame` (concret) + `Game` (quotient) |
| Surréels | Basique/Dyadique/Mul | + Division, séries de Hahn, Anniversaire, Pow |
| Nimbers | Basique/Corps | + Nat, SimplestExtension |
| Bibliothèque de jeux | modules CGT | modules amont (Impartial, Loopy, Specific…) |

## Approfondissements — ajouter un jeu à un autre

Placez côte à côte deux tas d’une allumette. À chaque tour, on joue dans un seul tas et le dernier joueur à jouer gagne. Le premier joueur gagne avec un tas, le second avec deux. La somme de deux copies d’une position gagnante peut donc être perdante pour celui qui commence. Retrouvez la traduction de cet exemple dans la partie consacrée aux nimbers. En consultant la signature importée, distinguez ce que la bibliothèque démontre de ce que la visite locale illustre par des exemples.

## Modules

| Fichier | Contenu |
|---------|---------|
| `CGTTour.lean` | Importe les modules amont `CombinatorialGames.*` et visite leurs types/instances/théorèmes clés via `#check` + docstrings (`IGame`/`Game`, `Surreal` + théorème de simplicité, `Nimber` + Sprague-Grundy), avec un tableau comparatif Mathlib-vs-amont. |
| `CGTTour_en.lean` | Sibling EN (Pattern A, namespace `_en`) — docstrings anglaises, mêmes `#check`. |

## Build

```bash
# Depuis ce répertoire (WSL requis)
lake build CGTTour
# Dépend de Mathlib4 + CombinatorialGames (deux dépendances git) — le premier build est lourd
```

## Citer, ne pas vendorer

Le dépôt amont est une **dépendance Lake** (`require CombinatorialGames from git`),
non vendorisée. Licence : **Apache-2.0**. Le fichier de visite est une exposition
originale construite au-dessus des résultats importés.

## Voir aussi

- **Amont** : [`vihdzp/combinatorial-games`](https://github.com/vihdzp/combinatorial-games) (Apache-2.0, Violeta Hernandez Palacios)
- **`knot_lean/`** — référence cette visite dans son tableau de dépendances (fondement en théorie des jeux de Conway)
- **`conway_lean/`** — Conway's Game of Life / Free Will Theorem (l'*autre* série Conway)
- **Epic #2651** — audit README/structure (série Lean)
- **EPIC #4980** — i18n Lean harmonisation (Option A sibling pair post-2026-07-04) : paire
  `CGTTour.lean` / `CGTTour_en.lean` + documentation `README.md` (FR) / `README.en.md` (mirror EN).

## Conclusion

Ce projet est une **visite guidée** (basée sur `#check`, 0 `sorry`) de la théorie
des jeux combinatoires qui vit désormais dans
[`vihdzp/combinatorial-games`](https://github.com/vihdzp/combinatorial-games),
importée comme dépendance Lake. Il existe parce que les modules CGT de Mathlib ont
été **retirés en février 2026** (PR [#35550](https://github.com/leanprover-community/mathlib4/pull/35550)),
et cette visite oriente les apprenants vers le lieu où vit désormais cette théorie.

### Ce qu'elle couvre

- **Jeux combinatoires** — `IGame` (pré-jeux concrets par ensembles d'options
  gauche/droite) et `Game` (le quotient à équivalence `≈` près), avec anniversaire
  et forme canonique.
- **Nombres surréels** — `Surreal` comme corps ordonné complet contenant tout corps
  ordonné ; le **théorème de simplicité** comme outil de calcul clé ; arithmétique
  de corps complète ; plongements dyadique et ordinal.
- **Nimbers** — ordinaux avec l'arithmétique de nim, issus des jeux impartiaux via
  le **théorème de Sprague-Grundy** ; un corps de caractéristique 2 (objectif long
  terme : prouver les nimbers algébriquement clos).

### Pourquoi elle existe

Mathlib a déprécié son code CGT (`SetTheory.Surreal/PGame/Game/Nimber`) au profit
du dépôt amont, dont l'autrice (vihdzp) est la même maintenante. Plutôt que
vendoriser ou redériver, la visite **cite** l'amont comme dépendance et exhibe ses
résultats via `#check` + docstrings — une exposition originale au-dessus de
théorèmes importés. Un tableau comparatif Mathlib-vs-amont documente la couverture
amont plus riche (modules amont vs modules CGT Mathlib).

### Où aller ensuite

- **Amont** : [`vihdzp/combinatorial-games`](https://github.com/vihdzp/combinatorial-games)
  (Apache-2.0, Violeta Hernandez Palacios) — le foyer actuel de la TJC en Lean.
- **Source** : Conway, J.H. — *On Numbers and Games* (2001).
- **Lié** : `conway_lean/` (Conway's Game of Life / Free Will — l'*autre* série
  Conway) et `knot_lean/` (réfère à cette visite dans son tableau de dépendances).
