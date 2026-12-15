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

## Choix de conception et sources

Les trois parcours progressifs Lean pour le choix social (ressources, prérequis, durées et notions par module) sont intégrés au [curriculum de formalisation symbolique](../../../../docs/curriculum/symbolic-formalization.md).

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
dans le carnet `../01b-Lean-SocialChoice-Formal.ipynb`.

## CI

Entrée `socialchoicecore` dans `scripts/lean/ci_lakes.json` : sorry-baseline 0,
`axiom-fail-on-sorry`, Mathlib au pin du hub d'origine (`db584cd6`).
