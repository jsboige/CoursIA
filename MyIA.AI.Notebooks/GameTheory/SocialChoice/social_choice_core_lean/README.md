# social_choice_core_lean

Maison canonique du **choix social formalisé** de CoursIA. Issue #24183 (tranche T3,
2026-11-08) : la lib `SocialChoice` descend du hub `game_theory_lean` vers
`GameTheory/SocialChoice/social_choice_core_lean`, à côté des carnets qui la citent
doctrine R1 — « le site d'un lake suit les carnets qui l'utilisent », validée par le
user le 2026-11-02.

## Contenu (modules FR/EN + umbrella)

| Module | Ce qu'il porte |
|---|---|
| `Basic` / `Framework` | Préférences, profils, fonctions de bien-être social (socle `Finset`/Mathlib) |
| `Arrow` | Théorème d'impossibilité d'Arrow — **preuve alternative déclarée** (port d'`asouther4/lean-social-choice`, Geanakoplos 2005 par pivot) |
| `Sen` | Théorème d'impossibilité de Sen (libéralisme minimal + Pareto) |
| `AMD` | Résultats d'existence type Arrow–Milgrom–Dummett |
| `Groves` | Mécanismes de Groves (incitations à révéler) |
| `MechanismDesign` | 32 théorèmes de design de mécanismes |
| `Voting` | Méthodes de vote et propriétés (21-22 théorèmes) |
| `SortedListCounting` | Combinatoire de comptage ordonné (lemmes techniques) |

Total mesuré au déplacement : **149 théorèmes, 178 définitions, 0 `sorry`** (CERTIFIED,
empreinte des blobs `d23a3651…` inchangée au `git mv`, 21 renommages R100).

## Théorèmes formalisés

*Les quatre résultats fondateurs formalisés (0 sorry) — de l'impossibilité d'Arrow et du
paradoxe de Sen jusqu'au théorème de l'électeur médian et à la véridicité de l'enchère de
Vickrey. La référence externe DominikPeters/SocialChoiceLean et ses différences de cadre
sont documentées dans le [README de `social_choice_lean_peters/`](../social_choice_lean_peters/README.md).*

```mermaid
flowchart TD
    FW["Framework  <i>Basic · Framework</i><br/>PrefOrder réflexif-total-transitif<br/>Profile · SWF · weak_pareto · ind_of_irr_alts · is_dictatorship"]
    ARROW["Arrow — impossibilité<br/>faible-Pareto + IIA ⟹ dictature<br/><i>Geanakoplos 2005, profils maketop/makebot</i>"]
    SEN["Sen — paradoxe libéral<br/>Pareto + libéralisme minimal ⟹ contradiction<br/><i>décisivité bidirectionnelle</i>"]
    VOTE["Vote<br/>Condorcet unique · électeur médian · Split Cycle · Banks"]
    VICK["Mécanismes — Vickrey<br/>second prix véridique · premier prix non-véridique"]

    FW --> ARROW
    FW --> SEN
    FW --> VOTE
    FW -.->|"théorie des incitations"| VICK
```

### 1. Théorème d'Impossibilité d'Arrow (Arrow's Impossibility Theorem)

**Dans `SocialChoice/Arrow.lean`** :

- **Énoncé** : Toute fonction de bien-être social sur au moins 3 alternatives qui satisfait :
  1. **Faible Pareto** : Si tout le monde préfère x à y, la société aussi
  2. **Indépendance des Alternatives Irrelevantes (IIA)** : Le classement social de x vs y dépend uniquement des classements individuels de x vs y

- **Conclusion** : Doit être une **dictature** (un individu détermine tous les classements sociaux)

- **Structure de la preuve** :
  1. **Lemme extrême** : Si tous placent b en haut ou en bas, la société aussi
  2. **Existence du pivot** : Chaque alternative a un individu pivot
  3. **Troisième étape** : Les pivots deviennent des dictateurs sur les paires non-b
  4. **Quatrième étape** : La dictature partielle s'étend à une dictature complète

*La preuve en quatre étapes de Geanakoplos (2005), des profils manipulés `maketop`/`makebot`
jusqu'à la dictature complète — chaque étape décharge la suivante :*

```mermaid
flowchart TD
    EXT["extremal_lemma<br/>tous placent b en haut/bas ⟹ société aussi<br/><i>via maketop_rel / makebot_rel</i>"]
    PIV["pivot_exists<br/>chaque alternative b a un individu pivot<br/><i>transition collective→individuelle</i>"]
    PDEX["pivot_is_dictator_except_b<br/>le pivot de b est dictateur sur les paires ≠ b<br/><i>par IIA + extremal_lemma</i>"]
    FULL["partial_dictator_is_full_dictator<br/>dictateur partiel ⟹ dictateur complet<br/><i>2 pivots coïncident sur b</i>"]
    ARROW["arrow · no_perfect_swf<br/>SWF (Pareto+IIA, ≥3 alt.) = dictature  <b>✓</b>"]

    EXT --> PIV --> PDEX --> FULL --> ARROW
```

### 2. Paradoxe de la Libéralité de Sen (Sen's Liberal Paradox)

**Dans `SocialChoice/Sen.lean`** :

- **Énoncé** : Aucune procédure de décision sociale ne peut simultanément satisfaire :
  1. **Critère de Pareto faible**
  2. **Libéralisme minimal** : Certains individus sont décisifs sur certaines paires

### 3. Théorie du vote (`Voting.lean`)

Port de chasenorman/Formalized-Voting (0 sorry). Le module couvre bien au-delà du seul
électeur médian :

- **Marges** (`margin_pos`, `margin_antisymm`, `margin_pos_iff_neg_rev`) : la marge
  majoritaire d'une paire encode l'écart de voix ; antisymétrie et caractérisation.
- **Gagnant/perdant de Condorcet** : `condorcet_winner_unique` (unicité du gagnant de
  Condorcet), `condorcet_winner_not_loser` (disjonction gagnant/perdant).
- **Préférences single-peaked et électeur médian** : `single_peaked_peak_unique` (pic
  unique), `single_peaked_peak_best` (le pic est le meilleur), puis
  **`median_voter_theorem`** et sa variante stricte `median_voter_theorem_strict` — pour
  des préférences single-peaked, la règle majoritaire sélectionne l'alternative préférée
  de l'électeur médian. Le noyau de comptage médian vit dans `SortedListCounting.lean`.
- **Cycles et acyclicité** : `cycle_length_pos`, `rotate_cycle`, `lt_acyclic`,
  `split_cycle_condorcet` (la règle **Split Cycle** de Holliday-Pacuit satisfait le
  critère de Condorcet).
- **Clones et tournois** : `clone_set_nonempty` (structure de clones), `banks_set_subset` /
  `banks_set_condorcet` (ensemble des gagnants de Banks).

### 4. Théorie des mécanismes — Enchère de Vickrey (`MechanismDesign.lean`)

Le projet s'étend au-delà du choix social pur vers la **théorie des mécanismes**
(incitations et véridicité) :

- **Véridicité de Vickrey** (`vickrey_truthful_bidder0`, `vickrey_truthful_bidder1`,
  `vickrey3_truthful_bidder0`) : dans une enchère au **second prix** (Vickrey), annoncer
  sa vraie valuation est une stratégie faiblement dominante — le mécanisme est *truthful*
  (incitation à révéler sa vraie valeur).
- **First-price non véridique** (`first_price_not_truthful`) : à l'inverse, l'enchère au
  **premier prix** n'est **pas** véridique (contre-exemple direct) — l'enchérisseur a
  intérêt à sous-évaluer sa vraie valeur.

## Choix de conception et sources

Les trois parcours progressifs Lean pour le choix social (ressources, prérequis, durées et notions par module) sont intégrés au [curriculum de formalisation symbolique](../../../../docs/curriculum/symbolic-formalization.md). Le guide complet des prérequis — parcours détaillés avec durées et compétences cibles, prérequis Mathlib par module, carte des dépendances entre modules, glossaire Lean / choix social et points d'entrée rapides — est préservé dans [LEAN_PREREQUISITES.md](LEAN_PREREQUISITES.md).

Le framework de ce lake utilise des préférences faibles `PrefOrder α` (réflexives,
totales et transitives). La préférence stricte `P` et l'indifférence `I` dérivent
d'une relation sous-jacente, conformément à la tradition de l'économie du bien-être
(Arrow 1951 ; Sen 1970). La preuve d'Arrow utilise un dictateur directionnel, suffisant
pour une fonction de bien-être social totale. La preuve de Sen retient une décisivité
bidirectionnelle, plus forte que la formulation unidirectionnelle de certains textes.

Les résultats présentés ici s'appuient notamment sur Geanakoplos (2005), *Three Brief
Proofs of Arrow's Impossibility Theorem* ; Sen (1970), *The Impossibility of a
Paretian Liberal* ; Black (1948), *On the Rationale of Group Decision-making* ; et
Holliday & Pacuit (2023) pour Split Cycle.

### Portage Lean 3 → Lean 4

Ce répertoire n'est pas un portage intégral de `asouther4/lean-social-choice` : seuls
`Basic.lean` (25 noms de déclarations repris sur 29) et `Arrow.lean` (19 sur 29) sont
des portages. `Voting.lean` (4 sur 53) est une réécriture ; `Sen.lean` (0 sur 4),
`MechanismDesign.lean`, `AMD.lean` et `SortedListCounting.lean` sont des ajouts CoursIA.
La mesure est décrite et sourcée dans la [NOTICE](SocialChoice/NOTICE.md), qui précise
la méthode de comptage, les résultats par module et l'état de licence des sources.

Les adaptations du code réellement repris comprennent le remplacement de `definition`
par `def`, la migration des tactiques vers Lean 4 (`split_ifs`, `rcases`), l'usage de
`Classical.dec` pour les instances `Decidable` non constructives et le maintien du
framework `PrefOrder` plutôt qu'une migration vers les typeclasses Mathlib.

## La preuve canonique d'Arrow vit ailleurs

Ce lake porte le **port d'asouther4** (preuve alternative déclarée, sans licence amont —
voir `NOTICE.md`). La **preuve canonique indépendante** (coalitions décisives, Lean core,
`Fin n`) vit dans `lean_game_defs/SocialChoice.lean`. La comparaison des deux
stratégies — axiomes atteints, longueur, généralité, ce que chacune enseigne — est
dans le carnet `../ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb`.

## CI

Entrée `socialchoicecore` dans `scripts/lean/ci_lakes.json` : sorry-baseline 0,
`axiom-fail-on-sorry`, Mathlib au pin du hub d'origine (`db584cd6`).
