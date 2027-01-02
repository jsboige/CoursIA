# Astar — English documentation companion

> **Convention.** This file is the **English translation of docstrings** in the
> `search_lean` lake. It is a **non-compiled Markdown companion** to the Lean 4
> sources — the **French `.lean` source remains the single source of truth** and
> is unchanged. Tactical `--` comments inside proof bodies are **not** mirrored
> (they remain French-only, tactic-bound). Module docstrings (`/-! ... -/`) and
> per-declaration docstrings (`/-- ... -/`) are translated.
>
> Source lake: [`MyIA.AI.Notebooks/Search/search_lean/`](./).
> Companion convention: PR #4980 rollout, option B (user decision 2026-07-02),
> pilot = PR #4998 (sudoku_lean). See #1650 (multilingual documentation EPIC).

---

## `lakefile.lean` — package manifest

**Module docstring (translated).**

A pedagogical Lean 4 project (with Mathlib) formalizing path bounds used in the A* optimality argument (Hart, Nilsson & Raphael, 1968). The operational optimality of the search remains unproved. See issue #4048 (roadmap #4038) and register #3801 (prong B "non-trivial problem" — addresses the "BFS vs degenerate A*" complaint on uniform-cost graphs, where the heuristic does not discriminate).

Approach: **abstract optimality lemma** (without modeling the full priority queue), as suggested by #4048. Model: weighted graph whose arcs are explicit (`edge : V → V → Option NNReal`: `some w` = existing arc of weight `w`, possibly zero; `none` = no arc — #34880), paths as lists of vertices, valid paths (`IsValidPath`, `PathFrom`), admissible/consistent heuristic (restricted to existing arcs), optimal cost `optimalCost` built on valid paths and attained on a finite vertex type (`Astar/OptimalCost.lean`), `hStar` = "true optimal remaining cost" (lower bound on the cost of paths leading to the goal). Those original statements concern paths and optimal cost. A separate partial relational search model is now provided by `Astar.SearchState`; it does not prove algorithmic optimality.

Companion notebooks (`Search-02-Uninformed-Python.ipynb` + `Search-03-Informed-Python.ipynb`, Search series, Part1-Foundations): pedagogical presentation + BFS-vs-A* counter-example on a weighted graph. The historical `Exploration_non_informée_et_informée_intro.ipynb` (formerly at Search root, archived 2026-07-03 in `../archive/`) covered the same material in a single document. The notebook wiring belongs to the Search series owner.

---

## `Astar.lean` — top-level aggregator

An aggregator that re-exports `Astar.Graph`, `Astar.Heuristic`, `Astar.Optimality`, `Astar.OptimalCost`, `Astar.Consistency`, `Astar.Examples` and the partial operational model `Astar.SearchState`.

Content of the sub-lake:

- `Astar.Graph` — abstract model: weighted directed graph with non-negative edges (`NNReal`), **existing arcs distinct from zero weight** (`edge : V → V → Option NNReal`, `HasArc`, `cost`), paths as lists of vertices, path cost as the sum of weights of consecutive arcs; `PathFrom` ranges only over **valid** paths.
- `Astar.Heuristic` — central definitions: heuristic `h : V → NNReal`, "true optimal remaining cost" `hStar`, **admissibility** (`h ≤ hStar`) and **consistency** (Bellman relaxation restricted to existing arcs, `h n ≤ cost n n' + h n'`).
- `Astar.Optimality` — flagship theorem (register **#3801** prong B "non-trivial problem", see also **#4048** and roadmap **#4038**): under an admissible heuristic, the `f = g + h` bound stays below the optimal cost at every point of an optimal path. Formalized as an **abstract optimality lemma**, without modeling the full priority queue.
- `Astar.OptimalCost` — the **optimal cost** (`optimalCost`) as the infimum of the costs of valid paths: existence, **attainment** by a path when the vertex type is finite (`exists_optimal_pathFrom`), and lower bound for a suffix (`optimal_suffix_le`).
- `Astar.Consistency` — locality/globality bridge: **consistency** (local per-arc condition) **implies admissibility** (global per-path condition), by **telescoping** along the arcs; also carries the `g + h` bound without `hStar` (`consistent_prefix_bound`).
- `Astar.Examples` — controlled witnesses on a three-vertex graph: absent arc rejected, zero-weight arc accepted, unreachable goal, and consistency restricted to existing arcs.

Scope: `Astar.SearchState` adds a partial relational model of frontier selection, closed vertices and stopping, with a proof of path validity over finite runs. It is not an executable priority queue or a proof of completeness or optimality; the reopening policy does not yet compare best known costs. Termination of the `graphNoReopen` variant on a finite vertex type is proved in `Astar.Termination`.

i18n convention #4980 (sibling pair): the sub-lake applies the convention ratified 2026-07-04 by ai-01 — **canonical FR + EN sibling `_en.lean` per module**, distinct namespace (`Astar` ↔ `Astar_en`) to avoid any name collision. The present file (`Astar.lean`) is the canonical French root; its English monolingual sibling `Astar_en.lean` is strictly additive (same imports, same order, imports byte-identical to the bit).

A companion markdown `Astar.en.md` completes the documentation with a narrative English translation outside compilation (option B #4980, `sudoku_lean` pilot PR #4998).

Companion notebooks, series `Search/Part1-Foundations/`: `Search-2-Uninformed.ipynb` (uninformed search: DFS, BFS, UCS, with the BFS-vs-UCS counter-example motivating A*) and `Search-3-Informed.ipynb` (admissible/consistent heuristics and optimality guarantee, in direct regard with the `Astar.Optimality` and `Astar.Consistency` proofs).

---

## `Astar/Graph.lean` — weighted graphs, arcs, valid paths, path cost

**Module docstring (translated).**

Abstract model for the A* optimality proof (issue #4048). A weighted directed graph with non-negative edges (`NNReal` ≡ ℝ≥0), paths viewed as lists of vertices, and the cost of a path as the sum of the costs of its consecutive arcs.

An **absent arc** and a **zero-cost arc** are two distinct things (#34880): `edge a b` is `none` in the first case, `some 0` in the second. A path leads from `start` to `goal` only if each of its consecutive arcs exists (`IsValidPath`).

### `WeightedGraph` — structure

Weighted directed graph. `edge a b = some w`: the arc `a → b` exists and costs `w` (non-negative, possibly zero); `edge a b = none`: there is no arc `a → b`. The non-negativity assumption (`NNReal`) is exactly the assumption required for A* optimality.

- **`edge : V → V → Option NNReal`** — (non-negative) cost of each directed arc, or `none` in the absence of an arc.

### `WeightedGraph.HasArc` — definition

The arc `a → b` exists. To be distinguished from `G.cost a b = 0`, which also holds for a zero-cost arc and, by convention, in the absence of an arc.

### `WeightedGraph.cost` — definition

Cost of the arc `a → b`. By convention `0` in the absence of an arc: `pathCost` only reads this value on the arcs of a valid path, all of which exist.

### `Path` — abbrev

A path is a list of consecutive vertices.

### `IsValidPath` — definition

**Valid** path: each of its consecutive arcs exists.

### `pathCost` — definition

Cost of a path = sum of the costs of its consecutive arcs.

    `pathCost [] = 0`, `pathCost [v] = 0` (a single vertex has no arc),
    `pathCost [v₀, v₁, v₂, ...] = cost v₀ v₁ + cost v₁ v₂ + ...`.

### `PathFrom` — definition

A path `p` goes from `start` to `goal`: it is non-empty, its first vertex is `start`, its last vertex is `goal`, and it is valid (each of its consecutive arcs exists).

### Support lemmas (Graph)

- `isValidPath_nil`, `isValidPath_singleton`, `isValidPath_cons_cons` (`@[simp]`).
- `IsValidPath.tail`, `IsValidPath.tail_of_ne_nil`, `IsValidPath.of_append_right`, `IsValidPath.drop`, `IsValidPath.of_append_left`, `IsValidPath.last_arc`, `IsValidPath.append`: validity of a tail, a suffix, a contiguous block, a prefix; the junction arc of a valid concatenation exists; valid paths concatenate when the junction is an existing arc.
- `pathCost_nil`, `pathCost_singleton`, `pathCost_cons_cons` (`@[simp]`); `pathCost_cons`, `pathCost_cons_head`; `cost_eq_of_edge` (on an existing arc, `cost` is the weight carried by `edge`); `cost_eq_zero_of_not_hasArc` (by convention `0` when there is no arc); `getLast?_cons_ne_nil`.
- `PathFrom.valid`, `PathFrom.head?`, `PathFrom.getLast?`, `PathFrom.cons` (existing arc `a → b` + valid path from `b` to goal ⇒ valid path from `a` to goal), `PathFrom.append`, `PathFrom.of_append_right`.
- `pathFrom_of_suffix` (any non-empty suffix `x :: suf` of a valid goal-reaching path is a valid path from `x` to goal, of lower or equal cost), `pathCost_cons_le` (extending a path cannot decrease its cost), `pathCost_append_le`, `pathCost_append`, `pathCost_remove_loop` (removing a loop costs nothing).

---

## `Astar/Heuristic.lean` — admissibility and consistency

**Module docstring (translated).**

Central definitions of A*. Let `hStar : V → NNReal` be the "true optimal remaining cost" (the minimal cost to reach the goal from each vertex). A heuristic `h : V → NNReal` is:

- **admissible** if `h n ≤ hStar n` for all vertices `n`: it never overestimates the optimal remaining cost;
- **consistent** (or monotone) if `h n ≤ cost n n' + h n'` for every **existing arc** `n → n'`: this is the "relaxation" of the Bellman equation (dynamic programming). Consistency implies admissibility (see `Consistency.lean`).

**Existing arcs only** (#34880). An absent arc is not a zero-cost arc: the consistency inequality bears only on pairs linked by an arc (`G.HasArc n n'`). Between two vertices with no arc in either direction, nothing links `h n` to `h n'`. Requiring the inequality for *all* pairs of vertices would on the contrary force `h n = h n'` (`unrestricted_consistency_eq`) and forbid any non-constant heuristic on a sparse-arc graph (witness `exHeuristic_consistent` in `Astar/Examples.lean`).

`hStar` stays abstract here; its characteristic lower-bound property on the cost of paths leading to the goal is stated in `Optimality.lean` (`IsTrueRemainingCost`). The optimal cost itself — a lower bound **attained** by a path, under explicit hypotheses — is built in `OptimalCost.lean` (`optimalCost`, `exists_optimal_pathFrom`).

### `Admissible` — definition

**Admissible heuristic**: never overestimates `hStar` (the true optimal remaining cost). Key hypothesis for A* optimality.

### `Consistent` — definition

**Consistent** (monotone) **heuristic**: relaxation of the Bellman equation along each **existing arc**. Consistency implies admissibility (`consistent_implies_admissible_bound`, cf `Astar/Consistency.lean`), and makes the quantity `f = g + h` grow along a path (`consistent_prefix_bound`).

### Basic properties of `Admissible` / `Consistent`

Founding companion lemmas (issue #4048): elementary properties of the two central predicates. We notably establish the **connection to Dijkstra**: with the zero heuristic `h ≡ 0`, A* reduces to Dijkstra's algorithm (uniform-cost search) — a standard textbook fact (Russell & Norvig, §3.5). All proved 0 `sorry`.

### `admissible_mono` — theorem

**Monotonicity of admissibility.** A heuristic everywhere bounded above by an admissible heuristic is itself admissible. Reusable combinator: to "trim" an over-optimistic heuristic while staying admissible.

### `admissible_min` — theorem

**Closure under minimum.** The pointwise minimum of two admissible heuristics is admissible. This is the theoretical basis for heuristic combination: taking `min` of several admissible heuristics preserves admissibility (and the resulting A* optimality).

### `hStar_admissible` — theorem

**The perfect heuristic is admissible.** The "true optimal remaining cost" `hStar` is itself admissible (upper bound of the set of admissible heuristics, in the sense that every admissible heuristic underestimates it).

### `zero_admissible` — theorem

**Connection to Dijkstra (admissibility).** The zero heuristic `h ≡ 0` is admissible (`0 ≤ hStar` everywhere, trivial in `NNReal` ≡ ℝ≥0). A* with the zero heuristic reduces to uniform-cost search (Dijkstra).

### `zero_consistent` — theorem

**Connection to Dijkstra (consistency).** The zero heuristic `h ≡ 0` is consistent (`0 ≤ cost + 0` on each arc, trivial in `NNReal`). Companion to `zero_admissible`.

### `unrestricted_consistency_eq` — theorem

**Unrestricted consistency forbids any variation between unrelated vertices.** If the inequality `h n ≤ cost n n' + h n'` were required for *all* pairs of vertices, two vertices with no arc in either direction would have equal values: hence `Consistent` quantifies over existing arcs.

---

## `Astar/Optimality.lean` — the f-bound (abstract lemma: suffix-cost bound)

**Module docstring (translated).**

Building block of the series (issue #4048, register #3801 — prong B "non-trivial problem"). We prove the **f-bound**: under an admissible heuristic, for every node `p.get i` of a path `p` going to the goal, `h(p.get i)` never exceeds the cost of the remaining suffix `pathCost (p.drop i)`. This is the mathematical core of the A* optimality argument (Hart, Nilsson & Raphael, 1968) — but **only this core**, in abstract form.

The lake now contains a partial relational model of search in `Astar.SearchState`, but no executable priority queue and **no A* optimality theorem**. The guarantee "admissible heuristic ⇒ A* returns a path of optimal cost" — **false** for the Graph-Search variant without re-opening (cf #14824) — is not proved.

`hStar` is a "true optimal remaining cost": lower-bound property `IsTrueRemainingCost` (the abstract form, cf #4048).

**Three things not to confuse** (#34880). (1) The lemma below bounds `h` by the cost of the **suffix** of a path. (2) The `g + h` bound — where `g` is the cost of the prefix already traversed — follows by adding the prefix cost (`admissible_prefix_bound`, below); under a **consistent** heuristic it is also obtained without `hStar` (`consistent_prefix_bound`, in `Astar/Consistency.lean`). (3) The optimal cost is not `hStar`: it is the **attained** lower bound built in `Astar/OptimalCost.lean`. None of these bounds is a theorem about the algorithm.

### The "true optimal remaining cost" `hStar`

#### `IsTrueRemainingCost` — definition

`hStar` is a **lower bound** on the cost of any valid path going from its first vertex to the goal. We keep here the abstract form (hypothesis), pedagogically cleaner (cf #4048).

**An arbitrary lower bound is not the optimal cost.** The hypothesis is satisfied by any function bounding path costs from below — the zero function (`zero_isTrueRemainingCost`), for instance. The optimal cost is the **attained** lower bound: `optimalCost G n goal` in `Astar/OptimalCost.lean`, defined for an arbitrary graph and realized by a valid path when `V` is finite and the goal reachable (`exists_optimal_pathFrom`).

### Auxiliary lemma: a suffix of a goal-reaching path also reaches the goal

#### `suffix_pathFrom` — lemma

If `p` goes from `start` to `goal`, then for any index `i`, the suffix `p.drop i` goes from `p.get i` to `goal`, and it is valid.

### Flagship theorem: f-bound and optimality

#### `admissible_head_bound` — theorem

**f-bound at the start.** Admissible heuristic + `hStar` lower bound ⇒ `h(start) ≤ pathCost(p)` for every path `p` going to the goal from `start`. This is the f-bound (`f = g + h`) at the starting point.

#### `admissible_le_suffix_cost` — theorem

**f-bound on a suffix (admissible heuristic).** Flagship theorem (issue #4048, register #3801), formerly `admissible_implies_optimal` (renamed by #14864: the statement bounds a suffix cost, it does not prove optimality).

Under an **admissible** heuristic, for every node `p.get i` of a path `p` going to the goal, `h(p.get i) ≤ pathCost(p.drop i)`: an admissible heuristic never exceeds the cost of the remaining suffix. This is the **f-bound** (`f = g + h`) at each node — the abstract core of the A* optimality argument (Hart, Nilsson & Raphael, 1968).

**Scope — what this theorem does not say.** It bounds the heuristic by the suffix cost; it does **not** prove that A* returns a path of optimal cost. The partial search relation does not prove optimality: the guarantee "admissible heuristic ⇒ optimal A*" (false for the Graph-Search variant without re-opening, cf #14824) is not a theorem of this lake. The `g + h` bound (prefix already traversed plus heuristic) follows by adding the prefix cost: `admissible_prefix_bound` below.

#### `admissible_prefix_bound` — theorem

**`g + h` bound on a prefix (admissible heuristic).** On a valid path `pre ++ x :: suf` going to the goal, the sum of the cost `g` of the **prefix already traversed** (`pathCost(pre)`) and of the heuristic at `x` does not exceed the cost of the whole path. Here `g` is the cost of the current prefix, not another cost.

This is the suffix lemma above, plus the prefix cost. Under a **consistent** heuristic, the same bound holds without `hStar` (`consistent_prefix_bound`, in `Astar/Consistency.lean`). It is not a theorem of optimality of the algorithm.

---

## `Astar/OptimalCost.lean` — the optimal cost, built and attained

**Module docstring (translated).**

The "optimal cost" from `start` to `goal` is defined here as the infimum of the costs of **valid** paths going from `start` to `goal` (`optimalCost`), and no longer as an abstract function `hStar` subject only to the hypothesis of being a lower bound (`IsTrueRemainingCost`). The distinction is substantial (#34880): any function bounding path costs from below satisfies `IsTrueRemainingCost` — the zero function, for instance — without being the cost of a path.

**Existence.** In `ℝ≥0`, the infimum always exists. When the goal is unreachable (`¬ Reaches G start goal`), it equals `0` by convention: it is not the cost of a path.

**Attainment.** When the goal is reachable and the vertex type is finite, the infimum is the cost of a valid path (`exists_optimal_pathFrom`). The argument holds in two steps, and the first holds for any vertex type:

1. every valid path is dominated by a valid path **without repetition**, of lower or equal cost (`exists_nodup_pathFrom`): removing a loop costs nothing, weights being non-negative;
2. on a finite type, repetition-free paths are finite in number, so among their costs there is a smallest one.

**Optimal suffix** (`optimal_suffix_le`): in a valid path passing through `x`, replacing the suffix starting at `x` by a suffix of optimal cost can only improve.

Nothing here speaks of the A* **algorithm**: `optimalCost` is the quantity that a correct search must find, not what it finds.

### `Reaches` — definition

`Reaches G start goal`: there exists a valid path from `start` to `goal`.

### `pathCostSet` — definition

Set of the costs of valid paths from `start` to `goal`.

### `optimalCost` — definition (`noncomputable`)

**Optimal cost** from `start` to `goal`: infimum of the costs of valid paths. It always exists in `ℝ≥0`, and equals `0` when the goal is unreachable — by convention, not because a path leads there.

### Lemmas

- `mem_pathCostSet`, `pathCostSet_nonempty_iff` (the goal is reachable exactly when the set of path costs is non-empty).
- `optimalCost_le` (every valid path from `start` to `goal` costs at least the optimal cost), `le_optimalCost` (a quantity bounding from below the cost of every valid path from `start` to `goal` is at most the optimal cost — provided the goal is reachable: otherwise the optimal cost is `0`, and a positive quantity does not bound it from below).
- `isTrueRemainingCost_iff` (a function is a lower bound on path costs exactly when it bounds from below the optimal cost of every start from which the goal is reachable).
- `optimalCost_isTrueRemainingCost` (the optimal cost is a lower bound on path costs), `zero_isTrueRemainingCost` (**an arbitrary lower bound is not a cost**: the zero function satisfies `IsTrueRemainingCost`, whatever the graph; this hypothesis alone says nothing of the cost to reach the goal).
- `optimalCost_self` (the optimal cost to stay in place is zero), `optimalCost_eq_zero_of_not_reaches` (unreachable goal: optimal cost `0` by convention; no path has that cost for all that).

### Loop removal

- `exists_repeat_of_not_nodup` — a path that goes back through a vertex writes `l₁ ++ a :: l₃ ++ a :: l₄`: a first passage through `a`, the loop `a :: l₃`, then a second passage through `a`.
- `exists_shorter_pathFrom` — removing a loop: if `l₁ ++ a :: l₃ ++ a :: l₄` is a valid path from `start` to `goal`, the path `l₁ ++ a :: l₄`, where the loop `a :: l₃` is removed, is a valid path of lower or equal cost, strictly shorter.
- `exists_nodup_pathFrom` — **loop removal.** Every valid path from `start` to `goal` is dominated by a valid path **without repetition** from `start` to `goal`, of lower or equal cost. No finiteness hypothesis: we only remove loops.

### `exists_optimal_pathFrom` — theorem (`[Fintype V]`)

**The optimal cost is attained** when the vertex type is finite and the goal is reachable: a valid path from `start` to `goal` costs exactly `optimalCost`. Without finiteness, a lower bound in `ℝ≥0` may not be attained.

### `optimal_suffix_le` — theorem

**Optimal suffix.** In a valid path `pre ++ x :: suf` going to the goal, replacing the suffix `x :: suf` by a suffix of optimal cost from `x` can only improve: `pathCost pre + optimalCost x goal ≤ pathCost (pre ++ x :: suf)`.

---

## `Astar/Consistency.lean` — consistency ⟹ admissibility (telescoping on valid paths)

**Module docstring (translated).**

Issue #4048 (target: admissibility from consistency — theorem `consistent_implies_admissible_bound`, corollary of `consistent_implies_path_bound`). **Consistency** (monotonicity per arc: `h n ≤ cost n n' + h n'`, on **existing arcs**) is a **local** condition; **admissibility** (`h n ≤ hStar n`) is a **global** condition. The bridge between the two is **telescoping**: along the arcs of a valid path `start = v₀ → v₁ → … → vₖ = goal`, consistency composes into

```
h(start) ≤ cost(v₀,v₁) + h(v₁)
         ≤ cost(v₀,v₁) + cost(v₁,v₂) + h(v₂)
         ≤ …
         ≤ pathCost(p) + h(goal).
```

Under the natural hypothesis `h(goal) = 0` (the heuristic vanishes at the goal), we get **`h(start) ≤ pathCost(p)` for every valid path `p` going to the goal** — the global bound that admissibility also provides (cf `admissible_head_bound` in `Optimality.lean`), obtained here without `hStar`.

**Three things not to confuse** (#34880).

1. **The whole-path lemma** (`consistent_implies_path_bound`): `h(start) ≤ pathCost(p)`.
2. **The `g + h` bound** (`consistent_prefix_bound`): on a valid path `pre ++ x :: suf`, `pathCost(pre) + h(x) ≤ pathCost(pre ++ x :: suf)`, where `g` is the cost of the **prefix already traversed**. The same inequality already holds under admissibility alone (`admissible_prefix_bound`, in `Optimality.lean`); what consistency adds is obtaining it without `hStar`, and the growth of `f = g + h` along arcs (`consistent_implies_f_monotone`).
3. **The optimal cost** (`optimalCost`, in `Astar/OptimalCost.lean`): it is the infimum of the costs of valid paths, **attained** by a path when the vertex type is finite (`exists_optimal_pathFrom`). A consistent heuristic vanishing at the goal bounds it from below (`consistent_le_optimalCost`).

None of these path-bound statements is a theorem of operational A* optimality. `Astar.SearchState` separately models selection, closed vertices and stopping as a partial relation, distinguishing tree search from graph policies. The guarantee "admissible heuristic ⇒ A* returns a path of optimal cost" is not proved there. See Hart, Nilsson & Raphael (1968).

### `consistent_telescope` — theorem

**Telescoping along a valid path.** For a **consistent** heuristic, the value at the head of a valid path `q` going from `a` to `b` does not exceed the cost of `q` plus the value at its end: `h(a) ≤ pathCost(q) + h(b)`. Only the **existing** arcs of `q` intervene, since `q` is valid.

### `consistent_implies_path_bound` — theorem

**Consistency ⟹ path bound (telescoping).** Target theorem #4048. A **consistent** heuristic vanishing at the goal (`h goal = 0`) never exceeds the cost of a valid path to the goal: for every valid path `p` from `start` to `goal`, `h(start) ≤ pathCost(p)`.

Consistency is local (per arc); by telescoping along the arcs of the path, it reaches the same global bound as admissibility (`h ≤ hStar ≤ pathCost`), without hypothesis on `hStar`. **Scope**: it is an inequality on paths, not an algorithm optimality theorem (see the module's framing note).

### `consistent_implies_admissible_bound` — theorem

**Consistency ⟹ admissibility in the path sense.** Immediate corollary of the telescoping: under a consistent heuristic vanishing at the goal, the heuristic at the start never exceeds the cost of a valid path to the goal — exactly the bound provided by admissibility (`admissible_head_bound`), reached here without any hypothesis on `hStar`.

### `consistent_le_optimalCost` — theorem

**A consistent heuristic vanishing at the goal bounds the optimal cost from below.** As soon as the goal is reachable from `start`, `h(start) ≤ optimalCost(start, goal)`.

### Phase 3: monotonicity of `f = g + h`

#### `consistent_prefix_bound` — theorem

**`g + h` bound under consistency.** On a valid path `pre ++ x :: suf` going to the goal, the sum of the cost `g` of the **prefix already traversed** (`pathCost(pre)`) and of the heuristic at `x` does not exceed the cost of the whole path. Here `g` is the cost of the current prefix, not another cost.

The same inequality holds under admissibility alone (`admissible_prefix_bound`, in `Optimality.lean`); consistency obtains it without `hStar`. It is not a theorem of optimality of the algorithm: see the module's framing note.

#### `consistent_implies_f_monotone` — theorem

**Consistency ⟹ `f = g + h` monotone.** Target theorem #4048 phase 3 (`consistent_implies_monotone_f`). Under a **consistent** heuristic, the evaluation function `f = g + h` (cost already traversed `g` plus heuristic `h`) is **increasing** along existing arcs: if the cost already traversed progresses by the arc weight (`g n' = g n + cost n n'`), then `f` does not decrease (`f n ≤ f n'`).

**Scope — what this theorem does not say.** This is the mathematical inequality that grounds, in the usual presentations of A*, the absence of re-expansion of closed vertices. The partial relational frontier and closed-set model does not yet prove the optimality property justifying this policy.

**Proof**: `g n' + h n' = g n + cost n n' + h n' ≥ g n + h n` by consistency (`h n ≤ cost n n' + h n'`), hence `linarith` after rewriting `g n'`.

Abstraction note: `g` is left as a parameter (not computed) — the result holds for any already-traversed cost function satisfying the per-arc advancement relation, independently of the specific path taken to reach it.

---

## `Astar/Examples.lean` — controlled witnesses on a three-vertex graph

**Module docstring (translated).**

The whole module is executable: the graph `exGraph` is finite, its arcs are given by an explicit function, and every statement is verified by computation.

The graph:

```
u --0--> v --2--> w
```

- the arc `u → v` exists and costs `0`;
- the arc `v → w` exists and costs `2`;
- there is no other arc: neither `u → w`, nor any backward arc, nor any loop.

This is the minimal counter-example to the confusion "absent arc = zero cost" (#34880). In the old model (`edge : V → V → ℝ≥0`, `0` meaning "no arc"), the pairs `(u, v)` and `(u, w)` carried the same weight `0`, and the invalid path `[u, w]` was distinguished from the valid path `[u, v]` only by a side hypothesis. Here, `exGraph.cost u v` and `exGraph.cost u w` both still equal `0` (`exGraph_cost_uv`, `exGraph_cost_uw`), yet `IsValidPath exGraph [u, v]` while `¬ IsValidPath exGraph [u, w]`.

The witnesses:

1. **Absent arc rejected**: `[u, w]` is not a valid path (`exGraph_path_uw_invalid`).
2. **Zero-weight arc accepted**: `[u, v]` is valid (`exGraph_path_uv_valid`).
3. **Valid chain accepted**: `[u, v, w]` is a valid path from `u` to `w` (`exGraph_path_uvw`), of cost `2` (`exGraph_cost_uvw`).
4. **Unreachable goal**: no valid path goes from `w` to `u` (`exGraph_not_reaches_wu`); the optimal cost then equals `0`, by convention (`exGraph_optimalCost_wu`).
5. **Consistency restricted to existing arcs**: `exHeuristic` equals `1` at `u` and `v`, `0` at `w`. It is consistent (`exHeuristic_consistent`) while `u` and `w`, unrelated, carry different values — unrestricted consistency would reject it (`exHeuristic_not_unrestricted`).

### Vertices and graph

- `ExVertex` — `inductive` (`u`, `v`, `w`, `deriving DecidableEq`) and a manual `Fintype` instance.
- `exGraph : WeightedGraph ExVertex` — edge `| .u, .v => some 0 | .v, .w => some 2 | _, _ => none`.
- Arc facts: `exGraph_edge_uv`, `exGraph_edge_vw`, `exGraph_edge_uw`, `exGraph_edge_w`, `exGraph_edge_au`, `exGraph_edge_vv`; `exGraph_cost_uv`, `exGraph_cost_uw`, `exGraph_cost_vw`; `exGraph_arc_uv`, `exGraph_arc_vw`; `exGraph_no_arc_of_edge_none`, `exGraph_no_arc_uw`, `exGraph_no_arc_wu`, `exGraph_no_arc_out_w`; `exGraph_arc_u_iff` (from `u`, the only existing arc goes to `v`), `exGraph_arc_v_iff` (from `v`, the only existing arc goes to `w`).

### Witnesses

- `exGraph_path_uw_invalid` — **Witness 1 — an absent arc is rejected.** `[u, w]` is not a valid path, although `exGraph.cost u w = 0`.
- `exGraph_path_uv_valid` — **Witness 2 — a zero-weight arc is accepted.** `[u, v]` is a valid path.
- `exGraph_path_uvw` — **Witness 3 — a valid chain is accepted.** `[u, v, w]` is a valid path from `u` to `w`.
- `exGraph_cost_uvw` — the path `[u, v, w]` costs `2`: the zero-weight arc does not count.
- `exGraph_cost_ge_two` — every valid path from `u` to `w` costs at least `2`: from `u`, one must go through `v` (zero-weight arc), then take the arc `v → w`.
- `exGraph_not_reaches_wu` — **Witness 4 — unreachable goal.** No valid path goes from `w` to `u`: `w` has no outgoing arc, so only `[w]` is valid from `w`, and it does not end at `u`.
- `exHeuristic` — example heuristic: `1` at `u` and `v`, `0` at the goal `w`.
- `exHeuristic_consistent` — **Witness 5 — consistency, restricted to existing arcs, accepts `exHeuristic`.** The consistency inequality only has to be checked on the two arcs of the graph.
- `exHeuristic_uw` — the vertices `u` and `w` are linked by no arc, in either direction, and carry different heuristic values.
- `exHeuristic_not_unrestricted` — **Unrestricted consistency is too strong.** If the inequality `h n ≤ cost n n' + h n'` were required for *all* pairs of vertices, it would force `h u = h w` (`unrestricted_consistency_eq`); `exHeuristic`, consistent, would violate it.
- `exGraph_optimalCost_uw` — **the optimal cost from `u` to `w` is `2`, and it is attained** — by `[u, v, w]`.
- `exGraph_optimalCost_wu` — **unreachable goal: optimal cost zero, without a path.** No path goes from `w` to `u`; the optimal cost equals `0`, by convention.
- `exGraph_zero_is_not_optimalCost` — **an arbitrary lower bound is not the optimal cost.** The zero function is a lower bound on path costs (`zero_isTrueRemainingCost`) while the optimal cost from `u` to `w` is `2`: `IsTrueRemainingCost` alone says nothing of the path to find.
- `exHeuristic_le_optimalCost` — a consistent heuristic vanishing at the goal bounds the optimal cost from below: here `exHeuristic u = 1 ≤ 2`.
- `exGraph_prefix_bound` — **witness of the `g + h` bound.** On the path `[u, v, w]`, at vertex `v`: the cost of the prefix already traversed `[u]` (`g = 0`), plus `h v = 1`, does not exceed the cost `2` of the path.
- `exPotential` — **perfect** heuristic for the goal `w`: the remaining optimal cost (`u ↦ 2`, `v ↦ 2`, `w ↦ 0`).
- `exPotential_consistent` — the perfect heuristic is consistent.
- `exPotential_u` — at `u`, the perfect heuristic equals the optimal cost.
