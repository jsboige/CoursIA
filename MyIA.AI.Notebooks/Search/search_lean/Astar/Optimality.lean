import Mathlib
import Astar.Graph
import Astar.Heuristic

/-!
# Astar.Optimality — borne en `f` (lemme abstrait : borne de suffixe)

Brique de la série (issue #4048, registre #3801 — prong B « problème non-trivial »).
On prouve la **borne en `f`** : sous une heuristique admissible, pour tout nœud
`p.get i` d'un chemin `p` allant au but, `h(p.get i)` ne dépasse jamais le coût du
suffixe restant `pathCost (p.drop i)`. C'est le cœur mathématique de l'argument
d'optimalité de A* (Hart, Nilsson & Raphael, 1968) — mais **seulement ce cœur**,
sous forme abstraite.

Le lake ne modélise **pas** l'algorithme A* (ni file de priorité, ni ensemble fermé,
ni chemin retourné) : il n'y a donc **aucun théorème d'optimalité d'A*** ici. La
garantie « heuristique admissible ⇒ A* renvoie un chemin de coût optimal » — **fausse**
pour la variante Graph-Search sans ré-ouverture (cf #14824) — n'est pas prouvée.

`hStar` est un « vrai coût optimal restant » : propriété de borne inférieure
`IsTrueRemainingCost` (la forme abstraite, cf #4048).

**Trois choses à ne pas confondre** (#34880). (1) Le lemme ci-dessous borne `h` par le
coût du **suffixe** d'un chemin. (2) La borne en `g + h` — où `g` est le coût du
préfixe déjà parcouru — s'en déduit en ajoutant le coût du préfixe
(`admissible_prefix_bound`, ci-dessous) ; sous heuristique **consistante**, elle
s'obtient aussi sans `hStar` (`consistent_prefix_bound`, dans
`Astar/Consistency.lean`). (3) Le coût optimal n'est pas `hStar` : c'est la borne
inférieure **atteinte** construite dans `Astar/OptimalCost.lean`. Aucune de ces bornes
n'est un théorème sur l'algorithme.
-/

namespace Astar

variable {V : Type*} (G : WeightedGraph V)

/-! ## Le « vrai coût optimal restant » `hStar` -/

/-- `hStar` est une **borne inférieure** sur le coût de tout chemin valide allant de son
    premier sommet au but. On garde ici la forme abstraite (hypothèse), plus propre
    pédagogiquement (cf #4048).

    **Une borne inférieure arbitraire n'est pas le coût optimal.** L'hypothèse est
    vérifiée par toute fonction minorant les coûts de chemins — la fonction nulle
    (`zero_isTrueRemainingCost`), par exemple. Le coût optimal est la borne inférieure
    **atteinte** : `optimalCost G n goal` dans `Astar/OptimalCost.lean`, défini pour un
    graphe quelconque et réalisé par un chemin valide quand `V` est fini et le but
    atteignable (`exists_optimal_pathFrom`). -/
def IsTrueRemainingCost (hStar : V → NNReal) (goal : V) : Prop :=
  ∀ (start : V) (p : Path V), PathFrom (G := G) start goal p → hStar start ≤ pathCost G p

/-! ## Lemme auxiliaire : un suffixe d'un chemin allant au but va encore au but -/

/-- Si `p` va de `start` à `goal`, alors pour tout indice `i`, le suffixe
    `p.drop i` va de `p.get i` à `goal`, et il est valide. -/
lemma suffix_pathFrom (p : Path V) (i : Fin p.length) (start goal : V)
    (hp : PathFrom (G := G) start goal p) : PathFrom (G := G) (p.get i) goal (p.drop i.val) := by
  obtain ⟨hnil, hhead, hlast, hvalid⟩ := hp
  have hi : i.val < p.length := i.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (p.drop i.val) ≠ []
    rw [Ne, List.drop_eq_nil_iff]
    omega
  · -- head? (p.drop i.val) = some (p.get i)
    rw [List.head?_drop, List.getElem?_eq_getElem hi]
    rfl
  · -- getLast? (p.drop i.val) = some goal
    have hne : ¬(p.length ≤ i.val) := by omega
    rw [List.getLast?_drop, if_neg hne]
    exact hlast
  · -- un suffixe d'un chemin valide est valide
    exact hvalid.drop i.val

/-! ## Théorème phare : borne en `f` (borne de suffixe) -/

/-- **Borne en `f` au départ.** Heuristique admissible + `hStar` borne inférieure ⇒
    `h(start) ≤ pathCost(p)` pour tout chemin `p` allant au but depuis `start`.
    C'est la borne en `f` (`f = g + h`) au point de départ. -/
theorem admissible_head_bound (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal p) : h start ≤ pathCost G p :=
  le_trans (hAdm start) (hStar_lb start p hp)

/-- **Borne en `f` sur un suffixe (heuristique admissible).** Pour tout nœud
    `p.get i` d'un chemin `p` allant au but, `h(p.get i) ≤ pathCost(p.drop i)` :
    la valeur de l'heuristique admissible ne dépasse jamais le coût du suffixe
    restant. C'est la borne en `f` (`f = g + h`) en chaque nœud — le cœur abstrait
    de l'argument d'optimalité de A* (Hart, Nilsson & Raphael, 1968).

    **Portée — ce que ce théorème ne dit pas.** Il borne l'heuristique par le coût
    du suffixe ; il ne prouve **pas** qu'A* renvoie un chemin de coût optimal. Le
    lake ne modélise ni file de priorité, ni ensemble fermé, ni chemin retourné :
    la garantie « heuristique admissible ⇒ A* optimal » (fausse pour la variante
    Graph-Search sans ré-ouverture, cf #14824) n'est pas un théorème de ce lake.
    La borne en `g + h` (préfixe déjà parcouru plus heuristique) s'en déduit en
    ajoutant le coût du préfixe : `admissible_prefix_bound` ci-dessous. -/
theorem admissible_le_suffix_cost (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start : V) (p : Path V) (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal p) (i : Fin p.length) :
    h (p.get i) ≤ pathCost G (p.drop i.val) := by
  apply le_trans (hAdm (p.get i))
  exact hStar_lb (p.get i) (p.drop i.val) (suffix_pathFrom G p i start goal hp)

/-- **Borne en `g + h` sur un préfixe (heuristique admissible).** Sur un chemin valide
    `pre ++ x :: suf` allant au but, la somme du coût `g` du **préfixe déjà parcouru**
    (`pathCost(pre)`) et de l'heuristique en `x` ne dépasse pas le coût du chemin
    entier. Ici `g` est le coût du préfixe courant, pas un autre coût.

    C'est le lemme de suffixe ci-dessus, auquel on ajoute le coût du préfixe. Sous
    heuristique **consistante**, la même borne vaut sans `hStar`
    (`consistent_prefix_bound`, dans `Astar/Consistency.lean`). Ce n'est pas un théorème
    d'optimalité de l'algorithme. -/
theorem admissible_prefix_bound (h hStar : V → NNReal) (hAdm : Admissible h hStar)
    (goal start x : V) {pre suf : Path V} (hStar_lb : IsTrueRemainingCost G hStar goal)
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + h x ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have hle := hStar_lb x (x :: suf) hsub
  have hadm := hAdm x
  have hpre := pathCost_append_le (G := G) pre (x :: suf)
  linarith

end Astar
