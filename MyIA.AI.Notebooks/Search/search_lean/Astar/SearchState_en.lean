import Astar.Graph_en

/-!
# A* search operational state

Relational model of a step: selection takes an element of minimal priority,
then the algorithm stops at the goal or expands the chosen vertex. The variants
specify whether a closed vertex may be reintroduced. This module does not
prove completeness or optimality of an execution; termination of the
`graphNoReopen` variant is proved in `Astar.Termination_en`.
-/

namespace Astar_en

variable {V : Type*}

/-- A frontier entry keeps the path together with its accumulated cost. -/
structure SearchEntry (V : Type*) where
  vertex : V
  path : Path V
  cost : NNReal

/-- Policy for handling an already closed vertex. -/
inductive SearchPolicy where
  | tree
  | graphNoReopen
  | graphReopen
  deriving DecidableEq

/-- Frontier, closed vertices and eventual result of an execution. -/
structure SearchState (V : Type*) where
  openEntries : List (SearchEntry V)
  closed : Set V
  result : Option (SearchEntry V)

/-- The initial state contains the singleton start path, with zero cost. -/
def InitialState (start : V) : SearchState V :=
  ⟨[⟨start, [start], 0⟩], ∅, none⟩

/-- A selected entry is present in the frontier and minimises `g + h`. -/
def Selected (h : V → NNReal) (s : SearchState V) (e : SearchEntry V) : Prop :=
  e ∈ s.openEntries ∧
    ∀ other ∈ s.openEntries, e.cost + h e.vertex ≤ other.cost + h other.vertex

/-- A policy without reopening does not put a closed vertex back in the frontier. -/
def CanEnqueue (policy : SearchPolicy) (s : SearchState V) (v : V) : Prop :=
  policy ≠ .graphNoReopen ∨ v ∉ s.closed

/-- Selecting an entry at the goal allows stopping; an empty frontier means failure. -/
inductive StopReason (goal : V) (h : V → NNReal) (s : SearchState V) : Type _ where
  | found (e : SearchEntry V) (selected : Selected h s e) (isGoal : e.vertex = goal)
  | exhausted (empty : s.openEntries = [])

/-- Stopping at the goal keeps the selected entry as the result. -/
def Finish (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) : Prop :=
  s.result = none ∧ Selected h s e ∧ e.vertex = goal ∧
  t.openEntries = s.openEntries ∧ t.closed = s.closed ∧ t.result = some e

/-- An entry is linked to the graph and its cost is that of its path. -/
def EntryValid (G : WeightedGraph V) (start : V) (e : SearchEntry V) : Prop :=
  PathFrom (G := G) start e.vertex e.path ∧ e.cost = pathCost G e.path

/-- The initial frontier contains only a valid path with its exact cost. -/
theorem initial_entries_valid (G : WeightedGraph V) (start : V) :
    ∀ entry ∈ (InitialState start).openEntries, EntryValid G start entry := by
  intro entry hentry
  simp [InitialState] at hentry
  subst entry
  simp [EntryValid, PathFrom]

/-- An extension preserves the path and follows an existing arc. -/
def Extends (G : WeightedGraph V) (parent child : SearchEntry V) : Prop :=
  G.HasArc parent.vertex child.vertex ∧ child.path = parent.path ++ [child.vertex] ∧
    child.cost = parent.cost + G.cost parent.vertex child.vertex

/-- Following an existing arc from a valid entry preserves validity and cost. -/
theorem extends_preserves_entry_valid (G : WeightedGraph V) (start : V)
    (parent child : SearchEntry V) (hv : EntryValid G start parent)
    (he : Extends G parent child) : EntryValid G start child := by
  obtain ⟨hp, hcost⟩ := hv
  obtain ⟨harc, hpath, hchildCost⟩ := he
  constructor
  · rw [hpath]
    apply PathFrom.append hp.1 (by simp) hp.valid (by simp) ?_ hp.head? (by simp)
    intro a b ha hb
    have ha' : a = parent.vertex := Option.some.inj (ha.symm.trans hp.getLast?)
    have hb' : b = child.vertex := by simpa using hb.symm
    subst a
    subst b
    exact harc
  · rw [hchildCost, hcost, hpath,
      pathCost_append (G := G) (a := parent.vertex) (b := child.vertex) hp.getLast? (by simp)]
    simp

/-- An expansion transition removes the chosen entry, closes its vertex in the
    graph variants and adds exactly the supplied successors. In case of
    reopening, the vertices of admitted successors are removed from the closed set.
    The selection of successors and the best-cost rule remain explicit hypotheses:
    this relation does not yet claim to implement complete A*. -/
def Expansion (policy : SearchPolicy) (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V)) : Prop :=
  Selected h s e ∧ s.result = none ∧
  s.openEntries.Perm (e :: remaining) ∧
  (∀ child ∈ children, Extends G e child ∧ CanEnqueue policy s child.vertex ∧
    (policy = .graphNoReopen → child.vertex ≠ e.vertex)) ∧
  t.openEntries = remaining ++ children ∧ t.result = none ∧
  t.closed = (match policy with
    | .tree => s.closed
    | .graphNoReopen => insert e.vertex s.closed
    | .graphReopen => {v | (v ∈ insert e.vertex s.closed) ∧
        ∀ child ∈ children, child.vertex ≠ v})

/-- If the whole frontier is valid, expansion preserves this property. -/
theorem expansion_preserves_valid_entries (policy : SearchPolicy) (G : WeightedGraph V)
    (start : V) (h : V → NNReal) (s t : SearchState V) (e : SearchEntry V)
    (remaining children : List (SearchEntry V))
    (hexp : Expansion policy G h s t e remaining children)
    (valid : ∀ entry ∈ s.openEntries, EntryValid G start entry) :
    ∀ entry ∈ t.openEntries, EntryValid G start entry := by
  intro entry hentry
  rw [hexp.2.2.2.2.1, List.mem_append] at hentry
  rcases hentry with hremaining | hchild
  · apply valid entry
    exact hexp.2.2.1.mem_iff.mpr (by simp [hremaining])
  · apply extends_preserves_entry_valid G start e entry
    · exact valid e hexp.1.1
    · exact (hexp.2.2.2.1 entry hchild).1

/-- A step finishes on the selected goal or expands an entry that is
    not the goal. An empty frontier is observed by `StopReason.exhausted`; it
    produces no transition. Without reopening, an already closed entry cannot
    be processed: a dedicated step allows removing an already closed entry.
    The expansion relation remains partial. -/
inductive SearchStep (policy : SearchPolicy) (G : WeightedGraph V) (goal : V)
    (h : V → NNReal) (s t : SearchState V) : Prop where
  | finish (e : SearchEntry V) (hf : Finish goal h s t e)
      (allowed : CanEnqueue policy s e.vertex) : SearchStep policy G goal h s t
  | expand (e : SearchEntry V) (remaining children : List (SearchEntry V))
      (notGoal : e.vertex ≠ goal) (allowed : CanEnqueue policy s e.vertex)
      (hexp : Expansion policy G h s t e remaining children)
      (treeComplete : policy = .tree → ∀ v, G.HasArc e.vertex v →
        ∃ child ∈ children, child.vertex = v)
      (noReopenComplete : policy = .graphNoReopen → ∀ v, G.HasArc e.vertex v →
        v ∉ s.closed → v ≠ e.vertex → ∃ child ∈ children, child.vertex = v)
      (reopenComplete : policy = .graphReopen → ∀ v, G.HasArc e.vertex v →
        v ≠ e.vertex → ∃ child ∈ children, child.vertex = v) :
      SearchStep policy G goal h s t
  | discardClosed (e : SearchEntry V) (remaining : List (SearchEntry V))
      (noReopen : policy = .graphNoReopen) (closed : e.vertex ∈ s.closed)
      (pending : s.result = none) (remove : s.openEntries.Perm (e :: remaining))
      (openEq : t.openEntries = remaining) (closedEq : t.closed = s.closed)
      (resultEq : t.result = none) : SearchStep policy G goal h s t

/-- Each transition preserves the validity of frontier entries. -/
theorem step_preserves_valid_entries (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (s t : SearchState V)
    (hs : SearchStep policy G goal h s t)
    (valid : ∀ entry ∈ s.openEntries, EntryValid G start entry) :
    ∀ entry ∈ t.openEntries, EntryValid G start entry := by
  cases hs with
  | finish _ hf _ =>
    rw [hf.2.2.2.1]
    exact valid
  | expand e remaining children _ _ hexp _ _ _ =>
    exact expansion_preserves_valid_entries policy G start h s t e remaining children hexp valid
  | discardClosed _ _ _ _ _ remove openEq _ _ =>
    intro entry hentry
    apply valid entry
    apply remove.mem_iff.mpr
    rw [openEq] at hentry
    simp [hentry]

/-- An execution is a finite, possibly empty, sequence of transitions. -/
abbrev SearchRun (policy : SearchPolicy) (G : WeightedGraph V) (goal : V)
    (h : V → NNReal) := Relation.ReflTransGen (SearchStep policy G goal h)

/-- Frontier validity propagates to any finite execution. -/
theorem run_preserves_valid_entries (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (s t : SearchState V)
    (run : SearchRun policy G goal h s t)
    (valid : ∀ entry ∈ s.openEntries, EntryValid G start entry) :
    ∀ entry ∈ t.openEntries, EntryValid G start entry := by
  induction run with
  | refl => exact valid
  | tail _ step ih =>
    exact step_preserves_valid_entries policy G start goal h _ _ step ih

/-- A result selected after an execution starting from a valid frontier
    carries a valid path to the goal and the exact cost of that path. -/
theorem run_finish_returns_valid (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (initial s t : SearchState V)
    (run : SearchRun policy G goal h initial s)
    (valid : ∀ entry ∈ initial.openEntries, EntryValid G start entry)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    PathFrom (G := G) start goal e.path ∧ e.cost = pathCost G e.path := by
  have he := run_preserves_valid_entries policy G start goal h initial s run valid e hf.2.1.1
  change PathFrom (G := G) start e.vertex e.path ∧ e.cost = pathCost G e.path at he
  rw [hf.2.2.1] at he
  exact he

/-- From the initial state, every result at the goal is a valid path at its exact cost. -/
theorem initial_run_finish_returns_valid (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (s t : SearchState V)
    (run : SearchRun policy G goal h (InitialState start) s)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    PathFrom (G := G) start goal e.path ∧ e.cost = pathCost G e.path :=
  run_finish_returns_valid policy G start goal h (InitialState start) s t
    run (initial_entries_valid G start) e hf

/-- In the complete tree variant, each outgoing arc has at least
    one corresponding entry. This property does not bound duplicates and does not
    by itself guarantee termination or optimality. -/
def CompleteTreeExpansion (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V)) : Prop :=
  Expansion .tree G h s t e remaining children ∧
    ∀ v, G.HasArc e.vertex v → ∃ child ∈ children, child.vertex = v

/-- A complete tree expansion represents every outgoing arc. -/
theorem complete_tree_expansion_covers_arc (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : CompleteTreeExpansion G h s t e remaining children)
    (v : V) (harc : G.HasArc e.vertex v) :
    ∃ child ∈ children, child.vertex = v :=
  hexp.2 v harc

/-- Model limitation: even if outgoing arcs exist, the relation allows
    an empty successor list. It therefore does not guarantee their exhaustiveness. -/
theorem tree_expansion_can_omit_children (G : WeightedGraph V) (h : V → NNReal)
    (s : SearchState V) (e : SearchEntry V) (remaining : List (SearchEntry V))
    (he : Selected h s e) (hr : s.result = none)
    (hp : s.openEntries.Perm (e :: remaining)) :
    ∃ t, Expansion .tree G h s t e remaining [] := by
  refine ⟨⟨remaining, s.closed, none⟩, ?_⟩
  simp [Expansion, he, hr, hp]

/-- A step never starts from a state that already contains a result. -/
theorem step_requires_no_result (policy : SearchPolicy) (G : WeightedGraph V)
    (goal : V) (h : V → NNReal) (s t : SearchState V)
    (hs : SearchStep policy G goal h s t) : s.result = none := by
  cases hs with
  | finish _ hf _ => exact hf.1
  | expand _ _ _ _ _ hexp _ _ _ => exact hexp.2.1
  | discardClosed _ _ _ _ pending _ _ _ _ => exact pending

/-- In tree search, the closed set does not filter successors. -/
theorem tree_can_enqueue (s : SearchState V) (v : V) : CanEnqueue .tree s v := by
  simp [CanEnqueue]

/-- Without reopening, a closed vertex cannot be added. -/
theorem closed_not_enqueued (s : SearchState V) (v : V) (hv : v ∈ s.closed) :
    ¬ CanEnqueue .graphNoReopen s v := by
  simp [CanEnqueue, hv]

/-- With reopening, membership in the closed set does not block adding. -/
theorem reopen_can_enqueue (s : SearchState V) (v : V) :
    CanEnqueue .graphReopen s v := by
  simp [CanEnqueue]

/-- An expansion without reopening contains no already closed successor. -/
theorem no_reopen_children_not_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (child : SearchEntry V) (hc : child ∈ children) : child.vertex ∉ s.closed := by
  have hcan := ((hexp.2.2.2.1 child hc).2.1)
  simpa [CanEnqueue] using hcan

/-- A reopening removes from the closed set the vertices actually added. -/
theorem reopened_child_not_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphReopen G h s t e remaining children)
    (child : SearchEntry V) (hc : child ∈ children) : child.vertex ∉ t.closed := by
  rw [hexp.2.2.2.2.2.2]
  simp only [Set.mem_ofPred_eq, not_and]
  intro _ h
  exact h child hc rfl

/-- If the frontier is empty, no entry can be selected. -/
theorem no_selection_of_empty (h : V → NNReal) (s : SearchState V)
    (empty : s.openEntries = []) (e : SearchEntry V) : ¬ Selected h s e := by
  intro he
  have hm := he.1
  rw [empty] at hm
  simp at hm

/-- An empty frontier cannot finish at the goal either. -/
theorem no_finish_of_empty (goal : V) (h : V → NNReal) (s t : SearchState V)
    (empty : s.openEntries = []) (e : SearchEntry V) : ¬ Finish goal h s t e := by
  intro hf
  exact no_selection_of_empty h s empty e hf.2.1

/-- An empty frontier allows no search transition. -/
theorem no_step_of_empty (policy : SearchPolicy) (G : WeightedGraph V)
    (goal : V) (h : V → NNReal) (s t : SearchState V)
    (empty : s.openEntries = []) : ¬ SearchStep policy G goal h s t := by
  intro hs
  cases hs with
  | finish e hf _ => exact no_selection_of_empty h s empty e hf.2.1
  | expand e _ _ _ _ hexp _ _ _ => exact no_selection_of_empty h s empty e hexp.1
  | discardClosed e remaining _ _ _ remove _ _ _ =>
    have hm : e ∈ s.openEntries := remove.mem_iff.mpr (by simp)
    rw [empty] at hm
    simp at hm

/-- Stopping at the goal effectively preserves the selected entry. -/
theorem finish_returns_selected (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    Selected h s e ∧ e.vertex = goal ∧ t.result = some e := by
  exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩

/-- After stopping at the goal, no new step is possible. -/
theorem finish_is_terminal (policy : SearchPolicy) (G : WeightedGraph V)
    (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    ¬ ∃ u, SearchStep policy G goal h t u := by
  rintro ⟨u, hu⟩
  have hn := step_requires_no_result policy G goal h t u hu
  rw [hf.2.2.2.2.2] at hn
  contradiction

/-- The selected vertex has a priority lower than every entry present. -/
theorem selected_le (h : V → NNReal) (s : SearchState V) (e other : SearchEntry V)
    (he : Selected h s e) (ho : other ∈ s.openEntries) :
    e.cost + h e.vertex ≤ other.cost + h other.vertex :=
  he.2 other ho

/-- When start and goal coincide, the search can stop immediately. -/
theorem initial_goal_step (G : WeightedGraph V) (start : V) (h : V → NNReal) :
    SearchStep .tree G start h (InitialState start)
      ⟨[⟨start, [start], 0⟩], ∅, some ⟨start, [start], 0⟩⟩ := by
  apply SearchStep.finish ⟨start, [start], 0⟩
  · simp [Finish, InitialState, Selected]
  · simp [CanEnqueue]

/-- When the start has one successor, a tree step produces it. -/
theorem initial_single_arc_step (G : WeightedGraph V) (start goal : V) (h : V → NNReal)
    (hne : start ≠ goal) (harc : G.HasArc start goal)
    (unique : ∀ v, G.HasArc start v → v = goal) :
    SearchStep .tree G goal h (InitialState start)
      ⟨[⟨goal, [start, goal], G.cost start goal⟩], ∅, none⟩ := by
  refine SearchStep.expand ⟨start, [start], 0⟩ []
    [⟨goal, [start, goal], G.cost start goal⟩] ?_ ?_ ?_ ?_ ?_ ?_
  · exact hne
  · simp [CanEnqueue]
  · simp [Expansion, Selected, InitialState, Extends, CanEnqueue, harc]
  · intro _ v hv
    have hv' : v = goal := unique v hv
    subst v
    simp
  · simp
  · simp

/-- With one outgoing arc to the goal, an execution reaches it at the arc cost. -/
theorem initial_single_arc_reaches_goal (G : WeightedGraph V) (start goal : V) (h : V → NNReal)
    (hne : start ≠ goal) (harc : G.HasArc start goal)
    (unique : ∀ v, G.HasArc start v → v = goal) :
    ∃ s t e, SearchRun .tree G goal h (InitialState start) s ∧
      Finish goal h s t e ∧ e.cost = G.cost start goal := by
  refine ⟨⟨[⟨goal, [start, goal], G.cost start goal⟩], ∅, none⟩,
    ⟨[⟨goal, [start, goal], G.cost start goal⟩], ∅,
      some ⟨goal, [start, goal], G.cost start goal⟩⟩,
    ⟨goal, [start, goal], G.cost start goal⟩, ?_, ?_, rfl⟩
  · exact Relation.ReflTransGen.single (initial_single_arc_step G start goal h hne harc unique)
  · simp [Finish, Selected]

/-- Witnesses: a frontier with two distinct priorities selects the minimal cost. -/
example : Selected (fun _ : Bool => 0)
    ⟨[⟨false, [false], 2⟩, ⟨true, [true], 1⟩], ∅, none⟩ ⟨true, [true], 1⟩ := by
  norm_num [Selected]

/-- Negative control: the entry with the higher cost cannot be selected. -/
example : ¬ Selected (fun _ : Bool => 0)
    ⟨[⟨false, [false], 2⟩, ⟨true, [true], 1⟩], ∅, none⟩ ⟨false, [false], 2⟩ := by
  norm_num [Selected]

/-- Selection uses `g + h`, not just the accumulated cost `g`. -/
example : Selected (fun v : Bool => if v then 0 else 3)
    ⟨[⟨false, [false], 1⟩, ⟨true, [true], 2⟩], ∅, none⟩ ⟨true, [true], 2⟩ := by
  norm_num [Selected]

/-- The smallest `g` can be rejected when its heuristic is larger. -/
example : ¬ Selected (fun v : Bool => if v then 0 else 3)
    ⟨[⟨false, [false], 1⟩, ⟨true, [true], 2⟩], ∅, none⟩ ⟨false, [false], 1⟩ := by
  norm_num [Selected]

end Astar_en
