# Théorie du Choix Social — Formulations Lean 4

> **⚑ Tombstone documentaire — home canonique déplacé.** Depuis la PR [#6058](https://github.com/jsboige/CoursIA/pull/6058)
> (EPIC [#4365](https://github.com/jsboige/CoursIA/issues/4365) Phase-4, 2026-07-11), les sept modules
> (Basic, Framework, Arrow, Sen, Voting, MechanismDesign, SortedListCounting) ont été **absorbés
> byte-identique** dans `game_theory_lean/SocialChoice/` (FR canonique + miroirs `_en.lean`
> Pattern A [#4980](https://github.com/jsboige/CoursIA/issues/4980)), puis **descendus le
> 2026-11-08** (#24183, tranche T3, 21 renommages R100) vers le lake autonome
> **[`SocialChoice/social_choice_core_lean/SocialChoice/`](../SocialChoice/social_choice_core_lean/SocialChoice/)** —
> le home canonique actuel (`@[default_target] lean_lib SocialChoice` dans le lakefile du nouveau
> lake). La certification no-sorry et le build Lake y sont repris via
> `.github/workflows/lean-ci-matrix.yml` (le wrapper `lean-social-choice.yml` a été absorbé dans
> la matrice par #17374).
>
> **Ce répertoire n'est plus un lake.** La coquille technique (`lakefile.lean`, `lean-toolchain`,
> `lake-manifest.json`) a été retirée (follow-up #4365) : elle faisait passer le dossier pour un lake
> vivant auprès de tout outil énumérant les lakes par leur `lakefile*` (p. ex. `check_i18n_siblings`),
> alors qu'il ne contenait **plus aucun module** depuis l'absorption. Ne subsistent que les 3
> markdown (`README`, `STATUS`, `LEAN_PREREQUISITES`) — documentation historique, choix de
> design et prérequis pédagogiques — conservés comme tombstone. La **NOTICE
> d'attribution** a rejoint son code le 2026-11-02 : elle vit désormais au home canonique
> ([`NOTICE.md`](../SocialChoice/social_choice_core_lean/SocialChoice/NOTICE.md)).
>
> **⚑ Sortie programmée — tranche T3 de [#24183](https://github.com/jsboige/CoursIA/issues/24183).**
> T3 (« une arborescence qu'on lit ») prévoit de **retirer cette coquille**, *après une preuve de
> préservation de ses documents*. La preuve est livrée plus bas, section « Preuve de
> préservation » : elle établit que **le retrait ne peut pas avoir lieu en l'état** — deux des
> trois markdown restants portent un contenu qui n'existe nulle part ailleurs et sont atteints
> par des liens entrants actifs. La conservation est donc motivée, et datée.
> Le contenu
> mathématique (théorèmes, preuves) vit dans le home canonique ; la suite de ce README le décrit
> tel qu'il existait **historiquement** ici, et reste **entièrement valable**.

Ce répertoire est l'**archive** des formalisations mathématiques de la théorie du choix social en Lean 4, développées dans le cadre de la série GameTheory. Les sources actives vivent dans [`SocialChoice/social_choice_core_lean/SocialChoice/`](../SocialChoice/social_choice_core_lean/SocialChoice/).

## Vue d'ensemble

| Statistique | Valeur |
|-------------|--------|
| Théorèmes/Lemmas | voir catalogue (0 sorry, modules absorbés) |
| sorry restants | 0 |
| Toolchain | celle du home canonique, [`social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/) — `leanprover/lean4:v4.33.0` |
| Dépendances | Mathlib4, Lake |

**Statut formel** : les **sept** modules (Basic, Framework, Arrow, Sen, Voting,
MechanismDesign, SortedListCounting) sont **FORMAL-CERTIFIED** (0 sorry). Voir
le home canonique [`SocialChoice/social_choice_core_lean/SocialChoice/`](../SocialChoice/social_choice_core_lean/SocialChoice/) — `FORMAL_STATUS.md` archive-shell a été retiré (#9535 item 6, absorption post-#4365 documentée PR #7018).

## Théorèmes formalisés

*Les quatre résultats fondateurs formalisés (0 sorry, modules absorbés) — de l'impossibilité de
Arrow et du paradoxe de Sen jusqu'au théorème de l'électeur médian et à la véridicité de
l'enchère de Vickrey :*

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

### 0. DominikPeters/SocialChoiceLean (référence externe)

Un dépôt de référence majeur pour la formalisation du choix social en Lean 4 :

- **Auteur** : Dominik Peters (University of Glasgow)
- **Dépôt** : https://github.com/DominikPeters/SocialChoiceLean
- **Licence** : MIT

Résultats formalisés par Peters :
- **Gibbard-Satterthwaite** : Manipulabilité stratégique implique dictature (>= 3 candidats)
- **Duggan-Schwartz** : Extension au multi-winner avec optimist/pessimist strategyproofness
- **4 impossibilités Condorcet** : Participation, Reinforcement, Strategyproofness, Anon+Neutral+Resolute
- **15+ règles de vote** avec vérification d'axiomes : Split Cycle, Schulze, Copeland, Black, IRV, Borda, etc.

**Intégration dans notre projet** (3 phases) :
1. **Phase 1** (ce dépôt) : Citations et références croisées
2. **Phase 2** : Projet Lake séparé ([`social_choice_lean_peters/`](../SocialChoice/social_choice_lean_peters/)) ; notebook compagnon de tour prévu (pas encore créé)
3. **Phase 3** : Portage sélectif dans notre framework `PrefOrder` (impossibilités Condorcet, règles de scoring)

**Différences de framework** :


| Aspect | Notre projet (ChaseNorman) | DominikPeters |
|--------|---------------------------|---------------|
| Type de préférence | `PrefOrder α` (réflexif, total, transitif) | `LinearOrder A` (strict, Mathlib) |
| Règle de vote | `SCC ι σ` (types fixés) | `VotingRule` (polymorphe sur V, A) |
| Toolchain | `v4.31.0-rc1` | `v4.27.0-rc1` (pin commit `d679d950`) |

### 1. Théorème d'Impossibilité d'Arrow (Arrow's Impossibility Theorem)

**Dans `SocialChoice/Arrow.lean`** :

- **Énoncé** : Toute fonction de welfare social sur au moins 3 alternatives qui satisfait :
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

### 3. Théorie du vote (Voting.lean)

**Dans `SocialChoice/Voting.lean`** (port de chasenorman/Formalized-Voting, voir catalogue,
0 sorry). Le module couvre bien au-delà du seul électeur médian :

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

### 4. Théorie des mécanismes — Enchère de Vickrey (MechanismDesign.lean)

**Dans `SocialChoice/MechanismDesign.lean`** (voir catalogue, 0 sorry). Le projet s'étend
au-delà du choix social pur vers la **théorie des mécanismes** (incitations et véridicité) :

- **Véridicité de Vickrey** (`vickrey_truthful_bidder0`, `vickrey_truthful_bidder1`,
  `vickrey3_truthful_bidder0`) : dans une enchère au **second prix** (Vickrey), annoncer
  sa vraie valuation est une stratégie faiblement dominante — le mécanisme est *truthful*
  (incitation à révéler sa vraie valeur).
- **First-price non véridique** (`first_price_not_truthful`) : à l'inverse, l'enchère au
  **premier prix** n'est **pas** véridique (contre-exemple direct) — l'enchérisseur a
  intérêt à sous-évaluer sa vraie valeur.

## Preuve de préservation — prérequis de la tranche T3 de #24183

La tranche T3 de [#24183](https://github.com/jsboige/CoursIA/issues/24183) (« une arborescence
qu'on lit ») prévoit de **retirer cette coquille**, *après une preuve de préservation de ses
documents*. La `NOTICE` d'attribution était le quatrième de ces documents avant de rejoindre son
code le 2026-11-02 (#24193) ; il en reste trois ici.

| Document | Contenu propre | Références entrantes vivantes | Disposition pour T3 |
|----------|----------------|------------------------------|---------------------|
| `NOTICE.md` | attribution : licences, sources (Geanakoplos 2005, Sen 1970), mesure de reprise depuis Lean 3 | — | **déjà préservé** — déplacé le 2026-11-02, vit depuis T3 (2026-11-08) au home canonique : [`NOTICE.md`](../SocialChoice/social_choice_core_lean/SocialChoice/NOTICE.md) |
| `STATUS.md` | instantané historique du lake (toolchain, table des sources, historique des commits) | aucune | **absorbable** — l'état actif est tenu par le lake autonome `social_choice_core_lean/` (README du lake, et §3 de [`LEAN_INVENTORY.md`](../LEAN_INVENTORY.md)) |
| `LEAN_PREREQUISITES.md` | trois parcours progressifs Lean 4 / Mathlib (débutant, intermédiaire, avancé), durées et prérequis par module | [`docs/curriculum/symbolic-formalization.md`](../../../docs/curriculum/symbolic-formalization.md), section « Lean pour le choix social — trois parcours » (lignes 38–126) | **préservé** — les trois parcours, durées, ressources, prérequis Mathlib par module, ordre de lecture et glossaire sont intégrés au curriculum ; les renvois du parcours symbolique pointent sur cette section |
| `README.md` | choix de design (lignes 232–244), sources académiques (246–253), reprise Lean 3→4 (255–262), structure et historique | [`game_theory_lean/README.md`](../game_theory_lean/README.md) §« Voir aussi » et navigation du site (`_quarto.yml`) | **contenu préservé** — choix `PrefOrder`, preuves directionnelle/bidirectionnelle et sources : README canonique du lake, section « Choix de conception » (lignes 25–39) ; reprise Lean 3→4 (README canonique, lignes 41–53) ; historique d'absorption, mesure et licence : [`NOTICE.md`](../SocialChoice/social_choice_core_lean/SocialChoice/NOTICE.md) (lignes 9–18, 100–166) ; structure active : §3 de [`LEAN_INVENTORY.md`](../LEAN_INVENTORY.md) (lignes 135–156) |
| `GameTheory/scripts/validate_lean_setup.py` (`check_social_choice_lean()`) | accepte un dossier absent ou sans `lakefile*`, refuse la résurrection du lake | [`tests/test_validate_lean_setup.py`](../tests/test_validate_lean_setup.py), tests `test_directory_absent_ok`, `test_tombstone_doc_only_ok` et `test_lakefile_resurrected_fails` | **dépendance code déjà conforme** — le retrait ultérieur du dossier est couvert; un `lakefile*` réapparu échoue |

**Conséquence pour T3.** Les contenus pédagogiques distinctifs du guide et du README ont été
préservés dans le curriculum et le README canonique ; le validateur
[`check_social_choice_lean()`](../scripts/validate_lean_setup.py) accepte déjà l'absence du
répertoire et refuse la résurrection du lakefile. Le retrait des trois Markdown et du répertoire
reste différé jusqu'à la reprise des liens entrants du README de l'ancien hub, de la navigation du
site et des autres références vérifiées au dépôt. `STATUS.md` est un instantané historique, son
état actif étant tenu dans l'inventaire et le lake canonique. La coquille reste donc conservée à ce
stade — la [NOTICE canonique](../SocialChoice/social_choice_core_lean/SocialChoice/NOTICE.md)
porte la date du déplacement.

## Structure des fichiers

> **⚑ Archive** — l'arborescence ci-dessous reflète la structure **historique** de ce lake.
> Depuis l'absorption [#6058](https://github.com/jsboige/CoursIA/pull/6058), les fichiers
> `SocialChoice.lean`, `SocialChoice/*.lean` et `examples/*.lean` ne sont **plus présents
> ici** : ils vivent dans [`SocialChoice/social_choice_core_lean/SocialChoice/`](../SocialChoice/social_choice_core_lean/SocialChoice/).
> La coquille technique (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`) a en outre été
> retirée (follow-up #4365) : ce répertoire n'est plus un lake. Ne subsistent que les 3 markdown
> (`README.md`, `STATUS.md`, `LEAN_PREREQUISITES.md`) comme tombstone documentaire — la `NOTICE`
> d'attribution a rejoint son code le 2026-11-02 (#24183), voir le renvoi en tête de ce fichier.

```text
social_choice_lean/                     (tombstone documentaire — plus un lake)
├── README.md                          # Documentation historique (cette tombstone)
├── STATUS.md                          # Statut (historique, figé à l'absorption)
├── LEAN_PREREQUISITES.md              # Prérequis pédagogiques Lean 4 / Mathlib
│
│   ── retiré (follow-up #4365) : lakefile.lean, lean-toolchain, lake-manifest.json ──
│   ── sources déplacées vers game_theory_lean/SocialChoice/ (PR #6058) ──
│   ── puis descendues vers SocialChoice/social_choice_core_lean/ (#24183, T3, 2026-11-08) ──
│
├── SocialChoice.lean                  # [DÉPLACÉ] Fichier d'imports principaux
└── SocialChoice/                      # [DÉPLACÉ] Module principal (fichiers absorbés, 0 sorry)
    ├── Basic.lean                    # Définitions de base (P, I, PrefOrder, QuasiOrder,
    │                                 # lemmes de transitivité, best/maximal elements)
    ├── Framework.lean                # Cadre SWF (Profile, SWF, weak_pareto, IIA,
    │                                 # is_dictatorship, maketop/makebot/makeabove)
    ├── Arrow.lean                   # Théorème d'Arrow (Geanakoplos 2005, 4 étapes)
    ├── Sen.lean                     # Paradoxe de Sen (décisivité bidirectionnelle)
    ├── Voting.lean                  # Théorie du vote : margins, Condorcet (unique),
    │                                 # single-peaked, théorème de l'électeur médian,
    │                                 # Split Cycle, clones, tournois de Banks
    ├── MechanismDesign.lean         # Théorie des mécanismes : Vickrey (véridicité),
    │                                 # first-price non-véridique
    └── SortedListCounting.lean      # Lemmes de comptage médian (noyau du median voter)
```

Le projet `social_choice_lean_peters/` (désormais sous `SocialChoice/`) contient un projet Lake séparé qui importe DominikPeters/SocialChoiceLean en dépendance. Il sert de vérification de build et de référence pour le notebook [SC-02](../SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb) (qui inclut un tour du code `social_choice_lean`).

## Choix de design

### Préférences faibles vs strictes

Notre framework utilise des **préférences faibles** (`PrefOrder α` : réflexif, total, transitif) plutôt que des ordres linéaires stricts. Ce choix suit la tradition de l'économie du bien-être (Sen 1970, Arrow 1951) où la préférence stricte `P R x y` et l'indifférence `I R x y` sont dérivées d'une relation sous-jacente `R`. L'alternative — utiliser `LinearOrder` de Mathlib directement — est adoptée par DominikPeters/SocialChoiceLean mais rend les définitions moins directement comparables aux textes classiques de choix social.

### Dictateur directionnel

La définition de `is_dictatorship` dans `Arrow.lean` utilise un **dictateur directionnel** : un individu `d` tel que pour toute paire `(x, y)`, si `d` préfère strictement `x` à `y`, la société préfère strictement `x` à `y`. C'est suffisant dans le contexte d'une SWF qui produit une préférence totale — un dictateur directionnel est automatiquement un dictateur complet. Ce formulation simplifie la preuve d'extension (étape 4 de Geanakoplos 2005) par rapport à une définition qui exigerait la coïncidence exacte entre préférences individuelles et sociales.

### Décisivité bidirectionnelle dans Sen

Le paradoxe de Sen (`Sen.lean`) utilise `is_decisive_over` comme décisivité **bidirectionnelle** : un individu est décisif sur `{a, b}` s'il détermine le classement social dans les deux sens (a > b et b > a). Certains textes formulent la décisivité de manière unidirectionnelle. La version bidirectionnelle renforce l'hypothèse de libéralisme minimal et produit un paradoxe plus fort — tout résultat prouvé avec la version bidirectionnelle s'applique aussi à la version unidirectionnelle.

### Sources académiques

| Résultat | Source | Approche de preuve |
| ---------- | ------ | ------------------ |
| Arrow | Geanakoplos (2005), "Three Brief Proofs of Arrow's Impossibility Theorem" | Preuve par profils manipulés (maketop/makebot) |
| Sen | Sen (1970), "The Impossibility of a Paretian Liberal" | Contre-exemple direct par cas |
| Median Voter | Black (1948), "On the Rationale of Group Decision-making" | Comptage majoritaire sur single-peaked |
| Split Cycle | Holliday & Pacuit (2023) | Élimination des défaites dans les cycles |

### Reprise depuis Lean 3 — partielle et mesurée

Ce répertoire n'est pas un portage intégral de [asouther4/lean-social-choice](https://github.com/asouther4/lean-social-choice) : seuls `Basic.lean` (25 noms de déclarations repris sur 29) et `Arrow.lean` (19 sur 29) sont des portages ; `Voting.lean` (4 sur 53) est une réécriture, et `Sen.lean` (0 sur 4 — le paradoxe libéral est absent de l'amont, qui porte le théorème de Sen sur la fonction de choix), `MechanismDesign.lean`, `AMD.lean` et `SortedListCounting.lean` (0 chacun) sont des ajouts CoursIA. Taux complets et règle de comptage : [NOTICE.md](../SocialChoice/social_choice_core_lean/SocialChoice/NOTICE.md) (mesures du 2026-10-25). Sur la partie réellement portée, les adaptations principales :

- Remplacement des `definition` Lean 3 par `def` Lean 4
- Migration des tactiques Lean 3 vers Lean 4 (syntaxe `split_ifs`, `rcases`)
- Utilisation de `Classical.dec` pour les instances `Decidable` non-constructives
- Conservation du framework `PrefOrder` (pas de migration vers les typeclasses Mathlib)

## Dépendances

- **Lean 4** : Version stable (via `lean-toolchain`)
- **Mathlib4** : Bibliothèque standard de mathématiques formelles
- **Lake** : Gestionnaire de paquets pour Lean

## Construction et compilation

> **⚑ N'est plus un lake.** Depuis [#6058](https://github.com/jsboige/CoursIA/pull/6058), les sources
> ont été déplacées ; depuis le follow-up #4365, la coquille technique (`lakefile.lean`,
> `lean-toolchain`, `lake-manifest.json`) a été retirée. **`lake build` n'a plus d'effet ici** (plus
> de lakefile). Pour compiler et vérifier les preuves, utiliser le home canonique
> [`SocialChoice/social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/) :

```bash
cd MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_core_lean
lake exe cache get      # cache Mathlib (première fois)
lake build              # compile le lake autonome (0 sorry)
```

## Concepts clés formels

| Concept | Définition Lean |
|---------|----------------|
| `P R x y` | Préférence stricte : x est strictement préféré à y |
| `I R x y` | Indifférence : x et y sont également classés |
| `PrefOrder α` | Relation de préférence complète et transitive sur α |
| `Profile n α` | Affectation de préférences à n individus sur α |
| `SWF n α` | Fonction de welfare social : profiles → préférence sociale |
| `weak_pareto` | Condition d'unanimité |
| `ind_of_irr_alts` | Indépendance des alternatives irrelevantes |
| `is_dictatorship` | Existence d'un dictateur |

## Intégration avec la série GameTheory

Ces formalisations Lean sont les bases théoriques pour les notebooks de la sous-série `SocialChoice/` :

- [`ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb`](../SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb) : applications pratiques des formalisations (kernel Lean 4)
- [`ChoixSocial-03-Voting-Methods-Python.ipynb`](../SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) : simulations numériques des méthodes de vote (Python)
- Le tour des résultats de DominikPeters/SocialChoiceLean — backend [`social_choice_lean_peters/`](../SocialChoice/social_choice_lean_peters/) (notebook compagnon prévu, pas encore créé)

## Liens utiles

- [Documentation Mathlib4](https://leanprover-community.github.io/mathlib4_docs/)
- [Référence originale Arrow/Sen](https://github.com/asouther4/lean-social-choice) (Lean 3)
- [DominikPeters/SocialChoiceLean](https://github.com/DominikPeters/SocialChoiceLean) (Lean 4, MIT)
- [Série GameTheory](../README.md)

## Licence

Voir la licence du repository principal.

## Conclusion

Ce projet formalise en Lean 4 (**0 `sorry`**, voir catalogue en modules absorbés) les
résultats fondateurs de la théorie du choix social : le **théorème d'impossibilité
d'Arrow**, le **paradoxe libéral de Sen**, la **théorie du vote** (Condorcet, électeur
médian, Split Cycle) et la **véridicité de l'enchère de Vickrey** (théorie des mécanismes).
Tous les modules sont FORMAL-CERTIFIED et recompilables via `lake build` dans le home
canonique [`social_choice_core_lean/`](../SocialChoice/social_choice_core_lean/) (toolchain `v4.33.0`).

### Ce qui est prouvé

- **Arrow** (`Arrow.lean`) : toute fonction de welfare social (≥ 3 alternatives)
  satisfaisant faible-Pareto + IIA est une **dictature** — preuve structurée en
  quatre étapes à la Geanakoplos (2005), via profils manipulés `maketop`/`makebot`
  (`extremal_lemma` → `pivot_exists` → `pivot_is_dictator_except_b` →
  `partial_dictator_is_full_dictator` → `arrow` / `no_perfect_swf`).
- **Sen** (`Sen.lean`) : aucune procédure sociale ne réconcilie Pareto faible et
  libéralisme minimal (décisivité bidirectionnelle), par contre-exemple direct
  (`sen_impossibility`, `book_paradox_demonstrates_sen`).
- **Théorie du vote** (`Voting.lean`) : marges majoritaires, **unicité du gagnant de
  Condorcet**, préférences single-peaked, **théorème de l'électeur médian**
  (variante stricte comprise), acyclicité et règle **Split Cycle**, structure de clones
  et gagnants de Banks.
- **Théorie des mécanismes** (`MechanismDesign.lean`) : **véridicité de l'enchère de
  Vickrey** (2 et 3 enchérisseurs) et **non-véridicité de l'enchère au premier prix**.

### Pourquoi ça marche

Le framework repose sur des **préférences faibles** `PrefOrder α` (réflexif,
total, transitif), suivant la tradition d'économie du bien-être (Arrow 1951,
Sen 1970) : la préférence stricte `P` et l'indifférence `I` sont dérivées d'une
relation `R` sous-jacente, ce qui rend les définitions directement comparables
aux textes classiques. Arrow utilise un **dictateur directionnel** (suffisant
pour une SWF totale) ; Sen renforce l'hypothèse par une décisivité
**bidirectionnelle**, produisant un paradoxe plus fort (tout résultat
bidirectionnel implique l'unidirectionnel).

### Où aller ensuite

- **Sources** : Geanakoplos (2005), *Three Brief Proofs of Arrow's Impossibility
  Theorem* ; Sen (1970), *The Impossibility of a Paretian Liberal*.
- **Référence externe** : [`DominikPeters/SocialChoiceLean`](https://github.com/DominikPeters/SocialChoiceLean)
  (Gibbard-Satterthwaite, 15+ règles de vote, framework `LinearOrder` strict) —
  comparé dans la section « Différences de framework » ci-dessus.
- **Série** : notebooks [`GameTheory`](../README.md) — [SC-02](../SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb) (preuve formelle Lean, inclut le tour de `social_choice_lean`),
  [SC-03](../SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) (simulations Python).
