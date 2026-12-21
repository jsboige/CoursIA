# `search_lean` — Optimalité de A* en Lean 4 · ancrage Szpiro--Pasten 2026

Mini-projet Lean 4 (avec [Mathlib](https://github.com/leanprover-community/mathlib4))
formalisant le **cœur mathématique de l'optimalité de A*** : la borne en `f` sous
heuristique *admissible* — le mécanisme exact de l'argument d'optimalité
([Hart, Nilsson & Raphael, 1968](https://doi.org/10.1109/TSSC.1968.300136)) —
et, depuis [#16549](https://github.com/jsboige/CoursIA/issues/16549), le module
`Szpiro` qui ancre dans Mathlib les bornes de Szpiro--Pasten 2026 (hommage à Serre).

> **Issue** : [#4048](https://github.com/jsboige/CoursIA/issues/4048) —
> **Roadmap** : [#4038](https://github.com/jsboige/CoursIA/issues/4038) —
> **Registre** : [#3801](https://github.com/jsboige/CoursIA/issues/3801) (prong B
> « problème non-trivial »).

---

## Comment lire ce README — retrouver l’argument d’A* dans Lean

Le [carnet de recherche informée](../Part1-Foundations/Search-03-Informed.ipynb) donne à voir une file de candidats. À côté du premier but extrait, dessinez un chemin optimal quelconque. S’il n’a pas encore été entièrement parcouru, quel sommet de ce chemin reste représenté dans la file ?

Sur ce sommet, le coût d’un préfixe optimal et une estimation admissible du reste donnent une borne supérieure pour sa priorité `f`, égale au plus au coût optimal. Le but extrait a une priorité encore inférieure ou égale. Si l’estimation y vaut zéro, sa priorité est le prix du chemin trouvé. Le [carnet de formalisation](../Part1-Foundations/Search-03e-AStar-Optimality.ipynb) permet de retrouver dans les hypothèses du lemme ce que le dessin supposait sur la frontière.

## Motivation pédagogique : BFS vs A* sur un graphe pondéré

Le grief fondateur (registre #3801) : démontrer A* sur un **graphe à coût uniforme**
est un cas **dégénéré** — l'heuristique n'y discrimine rien et A* dégénère en BFS,
si bien qu'on ne *voit* pas la capacité distinctive de l'algorithme. Ce projet pose
au contraire le cadre **pondéré non-uniforme** où l'heuristique *sert* réellement,
et formalise rigoureusement **pourquoi** l'admissibilité garantit l'optimalité —
la propriété qui distingue A* d'une simple recherche en largeur.

Le notebook compagnon historique
[`Exploration_non_informée_et_informée_intro.ipynb`](../_archive/Exploration_non_informée_et_informée_intro.ipynb)
(archivé en 2026-07-03, tranche 8/8 du plan #5081) puis ses successeurs officiels
[`Search-02-Uninformed.ipynb`](../Part1-Foundations/Search-02-Uninformed.ipynb)
et [`Search-03-Informed.ipynb`](../Part1-Foundations/Search-03-Informed.ipynb)
illustrent ceci en Python sur un terrain pondéré où A* exploite
l'heuristique pour explorer moins de nœuds que BFS.

## Approche : lemme d'optimalité abstrait

Plutôt que de modéliser intégralement la file de priorité (open/closed sets,
terminaison), on prouve le **lemme d'optimalité abstrait** (plus propre pédagogiquement,
cf #4048) : la **borne en `f`** qui est le mécanisme exact d'optimalité de A*.

- `f(nœud) = g(nœud) + h(nœud)` où `g` est le coût déjà parcouru et `h` l'heuristique ;
- si `h` est *admissible* (`h ≤ h*`, le vrai coût optimal restant), alors
  `f(nœud) ≤ coût optimal` le long du chemin optimal ;
- A* déploie le nœud de `f` minimal, donc ne dépasse jamais la frontière du coût
  optimal : il renvoie un chemin optimal.

## Modèle

| Concept | Formalisation |
|---|---|
| Sommets | type abstrait `V` |
| Graphe pondéré | `WeightedGraph V` (arêtes `V → V → ℝ≥0`, non-négatives) |
| Chemin | `Path V := List V` |
| Coût d'un chemin | `pathCost` : somme des poids des arcs consécutifs |
| Chemin `start → goal` | `PathFrom start goal p` (non-vide, débute en `start`, finit en `goal`) |
| Vrai coût restant | `hStar : V → ℝ≥0`, muni de `IsTrueRemainingCost` (borne inférieure sur le coût des chemins menant au but) |
| Admissible | `Admissible h hStar := ∀ n, h n ≤ hStar n` |
| Consistante | `Consistent h := ∀ n n', h n ≤ edge n n' + h n'` (relaxation de Bellman) |

## Modules

- [`Astar/Graph.lean`](Astar/Graph.lean) — `WeightedGraph`, `pathCost`, `PathFrom`.
- [`Astar/Heuristic.lean`](Astar/Heuristic.lean) — `Admissible`, `Consistent`.
- [`Astar/Optimality.lean`](Astar/Optimality.lean) — théorème phare (`admissible_le_suffix_cost`, anciennement `admissible_implies_optimal`).
- [`Astar/Consistency.lean`](Astar/Consistency.lean) — `consistent_implies_path_bound` (consistance ⟹ admissibilité, téléscopage).
- [`Szpiro.lean`](Szpiro.lean) / [`Szpiro_en.lean`](Szpiro_en.lean) — ancrage Mathlib des bornes de Pasten 2026 (#16549, voir section dédiée).

## Théorème phare

```lean
theorem admissible_le_suffix_cost
    (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom start goal p) (i : Fin p.length) :
    h (p.get i) ≤ pathCost G (p.drop i.val)
```

Sous heuristique admissible, pour tout nœud `p.get i` d'un chemin allant au but,
l'heuristique ne dépasse jamais le coût du suffixe restant `pathCost (p.drop i)`.
C'est la borne en `f` en chaque nœud — le mécanisme exact d'optimalité de A*.

**Preuve** (0 `sorry`) : `h(p.get i) ≤ hStar(p.get i)` (admissibilité) `≤ pathCost(p.drop i)`
(`hStar` borne inférieure, le suffixe étant lui-même un chemin allant au but). Deux
le pas via `le_trans`. Le fait clé : un suffixe d'un chemin allant au but va encore au
but (`suffix_pathFrom`).

*Mécanisme de la borne en `f` — pourquoi l'admissibilité garantit l'optimalité de A\** :*

```mermaid
flowchart TD
    WG["Graphe pondéré WeightedGraph V<br/>arêtes edge : V → V → ℝ≥0 (non-négatives)"]
    PATH["Chemin start → goal<br/>PathFrom start goal p · coût pathCost p"]
    HADM["Heuristique admissible<br/>Admissible h hStar : ∀ n, h n ≤ hStar n"]
    BOUND["Borne en f en chaque nœud<br/>h(p.get i) ≤ pathCost(p.drop i)<br/><i>admissible_le_suffix_cost (phase 1)</i>"]
    STAR["A* déploie le nœud de f = g + h minimal"]
    OPT["Chemin optimal renvoyé<br/>jamais au-delà de la frontière du coût optimal"]

    WG --> PATH
    PATH --> HADM
    HADM --> BOUND
    BOUND --> STAR
    STAR --> OPT
```

## Approfondissements — pourquoi garder une trace des réouvertures ?

Avec une heuristique consistante, passer d’un sommet à son voisin ne fait pas baisser la somme du prix déjà payé et du prix estimé. Additionnez les inégalités le long d’un chemin. Les valeurs intermédiaires s’annulent et il reste la propriété d’admissibilité lorsque l’estimation au but est nulle.

Pour relier le lemme à un programme, vérifiez aussi comment il traite un meilleur chemin vers un sommet connu. Quel invariant maintient-il sur les candidats restant à extraire ? Une preuve qui prend cet invariant comme hypothèse laisse cette vérification au lecteur de l’implémentation. Le module arithmétique sur Szpiro et Pasten partage l’environnement de compilation et se lit indépendamment.

## Consistance ⟹ admissibilité (téléscopage) — phase 2

```lean
theorem consistent_implies_path_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom start goal p) :
    h start ≤ pathCost G p
```

La **consistance** (`h n ≤ edge n n' + h n'`, condition *locale* par arc) implique
l'**admissibilité** (*globale*) par un **téléscopage** le long des arcs d'un chemin
`start = v₀ → v₁ → … → vₖ = goal` :

```text
h(start) ≤ edge(v₀,v₁) + h(v₁) ≤ edge(v₀,v₁) + edge(v₁,v₂) + h(v₂) ≤ … ≤ pathCost(p) + h(goal).
```

Sous l'hypothèse naturelle `h(goal) = 0`, il vient **`h(start) ≤ pathCost(p)` pour tout
chemin `p` allant au but** — exactement la borne globale que l'admissibilité fournit
aussi (`admissible_head_bound`), atteinte ici sans hypothèse sur `hStar`. C'est le
mécanisme exact qui rend A* optimal sous heuristique consistante : la fonction `f = g + h`
est alors croissante le long des chemins, donc aucun nœud n'est jamais ré-expansé.

**Preuve** (0 `sorry`, axiomes `[propext, Classical.choice, Quot.sound]`) : récurrence sur
la liste-chemin. Cas singleton `[goal]` : `pathCost = 0` et `h(goal) = 0`. Cas
`hd :: w :: rest'` : récurrence sur la queue donne `h w ≤ pathCost(w :: rest')`, la
consistance à l'arc `(hd, w)` donne `h hd ≤ edge(hd, w) + h w`, et
`pathCost(hd :: w :: rest') = edge(hd, w) + pathCost(w :: rest')` ; `linarith` conclut.

**Cadrage honnête.** Dans ce modèle abstrait, `hStar` n'est qu'une *borne inférieure* sur
les coûts de chemins (`IsTrueRemainingCost`), pas nécessairement le coût optimal *réalisé*.
Le téléscopage donne `h(start) ≤ pathCost(p)` pour **tout** chemin réalisé `p` — le
mécanisme exact d'optimalité de A* (« ne surestime jamais un coût de chemin réalisé »).
En déduire `h(start) ≤ hStar(start)` nécessiterait que `hStar` soit le *minimum atteint*
(graphe fini, chemins simples en nombre fini) : cette « réalisabilité de `hStar` » est
laissée ouverte (phase suivante, construction effective de `hStar`). On prouve donc ici
la **forme abstraite** suggérée par #4048.

## Consistance ⟹ `f = g + h` monotone (pas de ré-expansion) — phase 3

```lean
theorem consistent_implies_f_monotone (h : V → NNReal)
    (hCons : Consistent G h)
    (g : V → NNReal) (n n' : V)
    (hg : g n' = g n + G.edge n n') :
    g n + h n ≤ g n' + h n'
```

Sous une heuristique **consistante**, la fonction d'évaluation `f = g + h` (coût déjà
parcouru `g` + heuristique `h`) est **croissante** le long des expansions : si `g`
 progresse du poids de l'arc (`g n' = g n + edge n n'`), alors `f` n'augmente pas
(`f n ≤ f n'`). C'est le mécanisme exact qui rend A* **efficace** sous heuristique
consistante : la frontière de `f` ne recule jamais, donc **aucun nœud n'est jamais
ré-expansé** — par contraste avec une heuristique admissible (mais non consistante) qui
garantit l'optimalité (phase 1) mais autorise des ré-expansions.

**Preuve** (0 `sorry`, axiomes `[propext, Classical.choice, Quot.sound]`) :
`g n' + h n' = g n + edge n n' + h n' ≥ g n + h n` par consistance
(`h n ≤ edge n n' + h n'`), donc `linarith` après réécriture de `g n'`.

**Abstraction.** `g` est laissé paramètre (non calculé) : le résultat vaut pour toute
fonction de coût déjà parcouru satisfaisant la relation d'avancement par arc,
indépendamment du chemin spécifique. La formalisation de la **« non-ré-expansion »
elle-même** (modélisation de la file de priorité, open/closed sets, terminaison) est la
**phase 4** (cf #4048) — on prouve ici le **lemme mathématique central** qui en est la
cause exacte, pas l'algorithme complet.

*Synthèse — hiérarchie des propriétés d'heuristique : la consistance (forte, locale par
arc) garantit à la fois l'optimalité (via l'admissibilité qu'elle entraîne) ET
l'efficacité (monotonie de `f`) ; l'admissibilité seule garantit l'optimalité mais
autorise des ré-expansions :*

```mermaid
flowchart TD
    CONS["Heuristique consistante<br/>Consistent G h : h n ≤ edge n n' + h n'<br/><i>locale par arc (relaxation de Bellman)</i>"]
    TELE["consistent_implies_path_bound<br/><i>téléscopage le long du chemin</i><br/>h(start) ≤ pathCost(p)"]
    ADM["Heuristique admissible<br/>Admissible h hStar : h n ≤ hStar n<br/><i>globale</i>"]
    OPT["admissible_le_suffix_cost<br/><i>phase 1 — borne en f</i><br/>mécanisme exact d'optimalité"]
    MONO["consistent_implies_f_monotone<br/><i>phase 3 — f = g + h croissante</i>"]
    EFF["Efficacité<br/>aucun nœud jamais ré-expansé"]

    CONS --> TELE
    TELE --> ADM
    ADM --> OPT
    CONS --> MONO
    MONO --> EFF
```

## Szpiro — ancrage Mathlib des bornes de Pasten 2026 (#16549)

Le module [`Szpiro.lean`](Szpiro.lean) (miroir EN : [`Szpiro_en.lean`](Szpiro_en.lean))
est le sibling Lean du carnet
[`05-szpiro-pasten-2026.ipynb`](../../SciencesCalcul/Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb) :
Pasten 2026, *Improved Bounds for Szpiro's Conjecture* (arXiv 2609.17390) rend la borne
`h(E) ≪ N·log log N` **inconditionnelle** — elle était connue sous GRH — et prouve
`h(E) ≪_S N` pour les courbes semistables hors d'un ensemble fini.

La hauteur de Faltings `h(E)` n'existant pas dans Mathlib, les énoncés du papier sont
cités en prose fidèle (théorème 1.1, corollaires 1.2-1.3) **sans être formellement
prouvés** ; le module ancre ce qui, lui, se vérifie mécaniquement :

- la **factorisation admissible** `N = DM` (`AdmissibleFactorization` : `gcd(D,M) = 1`,
  `D` sans facteur carré, nombre **pair** de facteurs premiers), contrôlée sur les
  exemples `N = 30` du carnet — dont le contre-exemple de parité `D = 2` ;
- l'**identité `M·φ(D) ≤ N`** (`borne_shape_le_N`, conséquence de `φ(D) ≤ D`) : la
  quantité du théorème 1.1 ne dépasse jamais `N` ;
- le **discriminant** de la courbe témoin `E : y² = x³ + x + 1` (`delta_E : Δ = -496`,
  même convention que `delta_modele` du carnet) et sa non-singularité (`E_est_elliptique`).

## Construction

```bash
lake exe cache get   # récupère les .olean de Mathlib (pin db584cd6)
lake build Astar     # build de la librairie
```

Prérequis : [elan](https://github.com/leanprover/elan) (toolchain
`leanprover/lean4:v4.33.0`, voir `lean-toolchain`).

## État et suite

Ce livrable couvre les phases 1-3 (#4048) :

- [x] Scaffolding du lake (lakefile, toolchain, `.gitignore`)
- [x] Modèle (`WeightedGraph`, `pathCost`, `PathFrom`)
- [x] Définitions (`Admissible`, `Consistent`, `IsTrueRemainingCost`)
- [x] **Théorème phare `admissible_le_suffix_cost` (anciennement `admissible_implies_optimal`) — 0 `sorry`** (phase 1, PR #4090)
- [x] **`consistent_implies_admissible_bound`** (corollaire de `consistent_implies_path_bound`) — 0 `sorry` (phase 2, téléscopage de la consistance le long du chemin)
- [x] **`consistent_implies_f_monotone` — 0 `sorry`** (phase 3, `f = g + h` croissante ⇒ pas de ré-expansion)

Phases suivantes (suivi #4048) :

- [ ] Construction effective de `hStar` sur graphe fini (minimum sur chemins simples)
- [ ] Modélisation de la file de priorité et preuve « A* renvoie le chemin optimal » bout-en-bout

## Références

- P. E. Hart, N. J. Nilsson, B. Raphael, *A Formal Basis for the Heuristic Determination
  of Minimum Cost Paths*, IEEE Trans. Syst. Sci. Cybern. **4**(2), 1968.
- H. Pasten, *Improved Bounds for Szpiro's Conjecture*, arXiv 2609.17390 (2026),
  archivé `G:\Mon Drive\MyIA\IA\Bibliographie IA\NumberTheory\` — carnet compagnon
  [`05-szpiro-pasten-2026.ipynb`](../../SciencesCalcul/Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb).
- S. Russell, P. Norvig, *Artificial Intelligence: A Modern Approach*, §3.5 (A* Search).
- Notebooks compagnons : [`Search-02-Uninformed.ipynb`](../Part1-Foundations/Search-02-Uninformed.ipynb), [`Search-03-Informed.ipynb`](../Part1-Foundations/Search-03-Informed.ipynb) (le notebook historique [`Exploration_non_informée_et_informée_intro.ipynb`](../_archive/Exploration_non_informée_et_informée_intro.ipynb) est archivé depuis 2026-07-03).
