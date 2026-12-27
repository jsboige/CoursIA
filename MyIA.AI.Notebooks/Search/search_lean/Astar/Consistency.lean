import Mathlib
import Astar.Graph
import Astar.Heuristic
import Astar.Optimality
import Astar.OptimalCost

/-!
# Astar.Consistency — consistance ⟹ admissibilité (téléscopage sur les chemins valides)

Issue #4048 (cible : l'admissibilité déduite de la consistance — théorème `consistent_implies_admissible_bound`, corollaire de `consistent_implies_path_bound`). La **consistance**
(monotonie par arc : `h n ≤ cost n n' + h n'`, sur les **arcs existants**) est une
condition **locale** ; l'**admissibilité** (`h n ≤ hStar n`) est une condition
**globale**. Le pont entre les deux est un **téléscopage** : le long des arcs d'un
chemin valide `start = v₀ → v₁ → … → vₖ = goal`, la consistance se compose en

```
h(start) ≤ cost(v₀,v₁) + h(v₁)
         ≤ cost(v₀,v₁) + cost(v₁,v₂) + h(v₂)
         ≤ …
         ≤ pathCost(p) + h(goal).
```

Sous l'hypothèse naturelle `h(goal) = 0` (l'heuristique est nulle au but), il vient
**`h(start) ≤ pathCost(p)` pour tout chemin valide `p` allant au but** — c'est la
borne globale que l'admissibilité fournit aussi (cf `admissible_head_bound` dans
`Optimality.lean`), obtenue ici sans `hStar`.

**Trois choses à ne pas confondre** (#34880).

1. **Le lemme de chemin entier** (`consistent_implies_path_bound`) : `h(start) ≤ pathCost(p)`.
2. **La borne en `g + h`** (`consistent_prefix_bound`) : sur un chemin valide
   `pre ++ x :: suf`, `pathCost(pre) + h(x) ≤ pathCost(pre ++ x :: suf)`, où `g` est
   le coût du **préfixe déjà parcouru**. La même inégalité vaut déjà sous la seule
   admissibilité (`admissible_prefix_bound`, dans `Optimality.lean`) ; ce que la
   consistance ajoute, c'est de l'obtenir sans `hStar`, et la croissance de `f = g + h`
   le long des arcs (`consistent_implies_f_monotone`).
3. **Le coût optimal** (`optimalCost`, dans `Astar/OptimalCost.lean`) : c'est la borne
   inférieure des coûts des chemins valides, **atteinte** par un chemin quand le type
   des sommets est fini (`exists_optimal_pathFrom`). Une heuristique consistante nulle
   au but la minore (`consistent_le_optimalCost`).

Aucun de ces énoncés n'est un théorème sur l'**algorithme** de A* : le lake ne
modélise ni la sélection dans la file de priorité, ni la gestion des sommets fermés,
ni les conditions d'arrêt, et ne distingue pas la recherche arborescente de la
recherche dans le graphe, avec ou sans réouverture. La garantie « heuristique
admissible ⇒ A* renvoie un chemin de coût optimal » n'y est pas prouvée. Voir Hart,
Nilsson & Raphael (1968).
-/

namespace Astar

variable {V : Type*} (G : WeightedGraph V)

/-- **Téléscopage le long d'un chemin valide.** Pour une heuristique **consistante**, la
    valeur en tête d'un chemin valide `q` allant de `a` à `b` ne dépasse pas le coût de
    `q` plus la valeur au bout : `h(a) ≤ pathCost(q) + h(b)`. Seuls les arcs **existants**
    de `q` interviennent, puisque `q` est valide. -/
theorem consistent_telescope (h : V → NNReal) (hCons : Consistent G h) (a b : V)
    (q : Path V) (hq : PathFrom (G := G) a b q) :
    h a ≤ pathCost G q + h b := by
  have key : ∀ (q : Path V), IsValidPath G q → q.getLast? = some b →
      ∀ s : V, q.head? = some s → h s ≤ pathCost G q + h b := by
    intro q
    induction q with
    | nil => intro _ hlast; simp at hlast
    | cons hd tl ih =>
        intro hvalid hlast s hs
        have hhd : hd = s := by simpa using hs
        subst s
        cases tl with
        | nil =>
            have hdb : hd = b := by simpa using hlast
            rw [hdb]
            simp only [pathCost_singleton, zero_add, le_refl]
        | cons w rest' =>
            have hl2 : (hd :: w :: rest').getLast? = (w :: rest').getLast? :=
              getLast?_cons_ne_nil (List.cons_ne_nil _ _)
            have hlast' : (w :: rest').getLast? = some b := hl2.symm.trans hlast
            have hihw : h w ≤ pathCost G (w :: rest') + h b :=
              ih hvalid.2 hlast' w rfl
            have hcons := hCons hd w hvalid.1
            simp only [pathCost_cons_cons]
            linarith
  exact key q hq.valid hq.getLast? a hq.head?

/-- **Consistance ⟹ borne sur le chemin (téléscopage).** Théorème cible #4048
    (`consistent_implies_admissible_bound`). Une heuristique **consistante** nulle au but
    (`h goal = 0`) ne dépasse jamais le coût d'un chemin valide vers le but : pour
    tout chemin valide `p` de `start` à `goal`, `h(start) ≤ pathCost(p)`.

    La consistance est locale (par arc) ; par téléscopage le long des arcs du chemin,
    elle atteint la même borne globale que l'admissibilité (`h ≤ hStar ≤ pathCost`),
    sans hypothèse sur `hStar`. **Portée** : c'est une inégalité sur les chemins, pas un
    théorème d'optimalité de l'algorithme (voir la note de cadrage du module). -/
theorem consistent_implies_path_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom (G := G) start goal p) :
    h start ≤ pathCost G p := by
  have htel := consistent_telescope G h hCons start goal p hp
  rw [hGoal, add_zero] at htel
  exact htel

/-- **Consistance ⟹ admissibilité au sens du chemin.** Corollaire immédiat du
    téléscopage : sous une heuristique consistante nulle au but, l'heuristique au
    départ ne dépasse jamais le coût d'un chemin valide menant au but — exactement la
    borne que fournit l'admissibilité (`admissible_head_bound`), atteinte ici sans
    hypothèse sur `hStar`. -/
theorem consistent_implies_admissible_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0)
    (start : V) (p : Path V) (hp : PathFrom (G := G) start goal p) :
    h start ≤ pathCost G p :=
  consistent_implies_path_bound G h goal hCons hGoal start p hp

/-- **Une heuristique consistante nulle au but minore le coût optimal.** Dès que le but
    est atteignable depuis `start`, `h(start) ≤ optimalCost(start, goal)`. -/
theorem consistent_le_optimalCost (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0) (start : V)
    (hr : Reaches G start goal) :
    h start ≤ optimalCost G start goal :=
  le_optimalCost hr (fun p hp => consistent_implies_path_bound G h goal hCons hGoal start p hp)

/-! ## Phase 3 : monotonicité de `f = g + h` -/

/-- **Borne en `g + h` sous consistance.** Sur un chemin valide `pre ++ x :: suf` allant
    au but, la somme du coût `g` du **préfixe déjà parcouru** (`pathCost(pre)`) et de
    l'heuristique en `x` ne dépasse pas le coût du chemin entier. Ici `g` est le coût du
    préfixe courant, pas un autre coût.

    La même inégalité vaut sous la seule admissibilité
    (`admissible_prefix_bound`, dans `Optimality.lean`) ; la consistance l'obtient sans
    `hStar`. Ce n'est pas un théorème d'optimalité de l'algorithme : voir la note de
    cadrage du module. -/
theorem consistent_prefix_bound (h : V → NNReal) (goal : V)
    (hCons : Consistent G h) (hGoal : h goal = 0) (start x : V) (pre suf : Path V)
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + h x ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have htel := consistent_telescope G h hCons x goal (x :: suf) hsub
  rw [hGoal, add_zero] at htel
  exact le_trans (add_le_add_right htel (pathCost G pre))
    (pathCost_append_le (G := G) pre (x :: suf))

/-- **Consistance ⟹ `f = g + h` monotone.** Théorème cible #4048 phase 3
    (`consistent_implies_monotone_f`). Sous une heuristique **consistante**, la fonction
    d'évaluation `f = g + h` (coût déjà parcouru `g` + heuristique `h`) est **croissante**
    le long des arcs existants : si le coût déjà parcouru progresse du poids de l'arc
    (`g n' = g n + cost n n'`), alors `f` n'augmente pas (`f n ≤ f n'`).

    **Portée — ce que ce théorème ne dit pas.** C'est l'inégalité mathématique qui
    fonde, dans les présentations usuelles de A*, l'absence de ré-expansion des sommets
    fermés. La « non-ré-expansion » elle-même suppose une file de priorité et un
    ensemble fermé, que le lake ne modélise pas : ce n'est pas un théorème de ce lake.

    **Preuve** (1 ligne) : `g n' + h n' = g n + cost n n' + h n' ≥ g n + h n` par
    consistance (`h n ≤ cost n n' + h n'`), donc `linarith` après réécriture de `g n'`.

    Note d'abstraction : `g` est laissé paramètre (non calculé) — le résultat vaut pour
    toute fonction de coût déjà parcouru satisfaisant la relation d'avancement par arc,
    indépendamment du chemin spécifique emprunté pour l'atteindre. -/
theorem consistent_implies_f_monotone (h : V → NNReal)
    (hCons : Consistent G h)
    (g : V → NNReal) (n n' : V) (harc : G.HasArc n n')
    (hg : g n' = g n + G.cost n n') :
    g n + h n ≤ g n' + h n' := by
  rw [hg]
  linarith [hCons n n' harc]

end Astar
