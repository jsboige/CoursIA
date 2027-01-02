import Astar.Graph

/-!
# État opérationnel de recherche A*

Modèle relationnel d'une étape : la sélection prend un élément de priorité minimale,
puis l'algorithme s'arrête sur le but ou développe le sommet choisi. Les variantes
précisent si un sommet fermé peut être réintroduit. Ce module ne démontre pas
la complétude ni l'optimalité d'une exécution ; la terminaison de la variante
`graphNoReopen` est prouvée dans `Astar.Termination`.
-/

namespace Astar

variable {V : Type*}

/-- Une entrée de frontière garde le chemin ainsi que son coût accumulé. -/
structure SearchEntry (V : Type*) where
  vertex : V
  path : Path V
  cost : NNReal

/-- Politique de traitement d'un sommet déjà fermé. -/
inductive SearchPolicy where
  | tree
  | graphNoReopen
  | graphReopen
  deriving DecidableEq

/-- Frontière, sommets fermés et résultat éventuel d'une exécution. -/
structure SearchState (V : Type*) where
  openEntries : List (SearchEntry V)
  closed : Set V
  result : Option (SearchEntry V)

/-- L'état initial contient le chemin réduit au sommet de départ, de coût nul. -/
def InitialState (start : V) : SearchState V :=
  ⟨[⟨start, [start], 0⟩], ∅, none⟩

/-- Une entrée sélectionnée est présente dans la frontière et minimise `g + h`. -/
def Selected (h : V → NNReal) (s : SearchState V) (e : SearchEntry V) : Prop :=
  e ∈ s.openEntries ∧
    ∀ other ∈ s.openEntries, e.cost + h e.vertex ≤ other.cost + h other.vertex

/-- Une politique sans réouverture ne remet pas un sommet fermé dans la frontière. -/
def CanEnqueue (policy : SearchPolicy) (s : SearchState V) (v : V) : Prop :=
  policy ≠ .graphNoReopen ∨ v ∉ s.closed

/-- La sélection d'une entrée au but autorise l'arrêt ; la frontière vide signifie échec. -/
inductive StopReason (goal : V) (h : V → NNReal) (s : SearchState V) : Type _ where
  | found (e : SearchEntry V) (selected : Selected h s e) (isGoal : e.vertex = goal)
  | exhausted (empty : s.openEntries = [])

/-- L'arrêt sur le but conserve l'entrée sélectionnée comme résultat. -/
def Finish (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) : Prop :=
  s.result = none ∧ Selected h s e ∧ e.vertex = goal ∧
  t.openEntries = s.openEntries ∧ t.closed = s.closed ∧ t.result = some e

/-- Une entrée est reliée au graphe et son coût est celui de son chemin. -/
def EntryValid (G : WeightedGraph V) (start : V) (e : SearchEntry V) : Prop :=
  PathFrom (G := G) start e.vertex e.path ∧ e.cost = pathCost G e.path

/-- La frontière initiale ne contient qu'un chemin valide au coût exact. -/
theorem initial_entries_valid (G : WeightedGraph V) (start : V) :
    ∀ entry ∈ (InitialState start).openEntries, EntryValid G start entry := by
  intro entry hentry
  simp [InitialState] at hentry
  subst entry
  simp [EntryValid, PathFrom]

/-- Une extension conserve le chemin et suit un arc existant. -/
def Extends (G : WeightedGraph V) (parent child : SearchEntry V) : Prop :=
  G.HasArc parent.vertex child.vertex ∧ child.path = parent.path ++ [child.vertex] ∧
    child.cost = parent.cost + G.cost parent.vertex child.vertex

/-- Suivre un arc existant depuis une entrée valide préserve la validité et le coût. -/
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

/-- Une transition d'expansion retire l'entrée choisie, ferme son sommet dans les
    variantes de graphe et ajoute exactement les successeurs fournis. En cas de
    réouverture, les sommets des successeurs admis sont retirés de l'ensemble fermé.
    La sélection des successeurs et la règle de meilleur coût restent des hypothèses
    explicites : cette relation ne prétend pas encore implémenter A* complet. -/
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

/-- Si toute la frontière est valide, l'expansion conserve cette propriété. -/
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

/-- Une étape termine sur le but sélectionné ou développe une entrée qui n'est
    pas le but. Une frontière vide est observée par `StopReason.exhausted` ; elle
    ne produit pas de transition. Sans réouverture, une entrée déjà fermée ne peut
    être traitée : une étape dédiée permet de retirer une entrée déjà fermée.
    La relation d'expansion reste partielle. -/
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

/-- Chaque transition conserve la validité des entrées de la frontière. -/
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

/-- Une exécution est une suite finie, éventuellement vide, de transitions. -/
abbrev SearchRun (policy : SearchPolicy) (G : WeightedGraph V) (goal : V)
    (h : V → NNReal) := Relation.ReflTransGen (SearchStep policy G goal h)

/-- La validité de la frontière se propage à toute exécution finie. -/
theorem run_preserves_valid_entries (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (s t : SearchState V)
    (run : SearchRun policy G goal h s t)
    (valid : ∀ entry ∈ s.openEntries, EntryValid G start entry) :
    ∀ entry ∈ t.openEntries, EntryValid G start entry := by
  induction run with
  | refl => exact valid
  | tail _ step ih =>
    exact step_preserves_valid_entries policy G start goal h _ _ step ih

/-- Un résultat sélectionné après une exécution issue d'une frontière valide
    porte un chemin valide jusqu'au but et le coût exact de ce chemin. -/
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

/-- Depuis l'état initial, tout résultat au but est un chemin valide au coût exact. -/
theorem initial_run_finish_returns_valid (policy : SearchPolicy) (G : WeightedGraph V)
    (start goal : V) (h : V → NNReal) (s t : SearchState V)
    (run : SearchRun policy G goal h (InitialState start) s)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    PathFrom (G := G) start goal e.path ∧ e.cost = pathCost G e.path :=
  run_finish_returns_valid policy G start goal h (InitialState start) s t
    run (initial_entries_valid G start) e hf

/-- Dans la variante arborescente complète, chaque arc sortant possède au moins
    une entrée correspondante. Cette propriété ne borne pas les doublons et ne
    garantit pas à elle seule la terminaison ou l'optimalité. -/
def CompleteTreeExpansion (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V)) : Prop :=
  Expansion .tree G h s t e remaining children ∧
    ∀ v, G.HasArc e.vertex v → ∃ child ∈ children, child.vertex = v

/-- Une expansion arborescente complète représente tout arc sortant. -/
theorem complete_tree_expansion_covers_arc (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : CompleteTreeExpansion G h s t e remaining children)
    (v : V) (harc : G.HasArc e.vertex v) :
    ∃ child ∈ children, child.vertex = v :=
  hexp.2 v harc

/-- Limite du modèle : même si des arcs sortants existent, la relation autorise
    une liste vide de successeurs. Elle ne garantit donc pas leur exhaustivité. -/
theorem tree_expansion_can_omit_children (G : WeightedGraph V) (h : V → NNReal)
    (s : SearchState V) (e : SearchEntry V) (remaining : List (SearchEntry V))
    (he : Selected h s e) (hr : s.result = none)
    (hp : s.openEntries.Perm (e :: remaining)) :
    ∃ t, Expansion .tree G h s t e remaining [] := by
  refine ⟨⟨remaining, s.closed, none⟩, ?_⟩
  simp [Expansion, he, hr, hp]

/-- Une étape ne part jamais d'un état qui contient déjà un résultat. -/
theorem step_requires_no_result (policy : SearchPolicy) (G : WeightedGraph V)
    (goal : V) (h : V → NNReal) (s t : SearchState V)
    (hs : SearchStep policy G goal h s t) : s.result = none := by
  cases hs with
  | finish _ hf _ => exact hf.1
  | expand _ _ _ _ _ hexp _ _ _ => exact hexp.2.1
  | discardClosed _ _ _ _ pending _ _ _ _ => exact pending

/-- En recherche arborescente, l'ensemble fermé ne filtre pas les successeurs. -/
theorem tree_can_enqueue (s : SearchState V) (v : V) : CanEnqueue .tree s v := by
  simp [CanEnqueue]

/-- Sans réouverture, un sommet fermé ne peut pas être ajouté. -/
theorem closed_not_enqueued (s : SearchState V) (v : V) (hv : v ∈ s.closed) :
    ¬ CanEnqueue .graphNoReopen s v := by
  simp [CanEnqueue, hv]

/-- Avec réouverture, l'appartenance à l'ensemble fermé ne bloque pas l'ajout. -/
theorem reopen_can_enqueue (s : SearchState V) (v : V) :
    CanEnqueue .graphReopen s v := by
  simp [CanEnqueue]

/-- Une expansion sans réouverture ne contient aucun successeur déjà fermé. -/
theorem no_reopen_children_not_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (child : SearchEntry V) (hc : child ∈ children) : child.vertex ∉ s.closed := by
  have hcan := ((hexp.2.2.2.1 child hc).2.1)
  simpa [CanEnqueue] using hcan

/-- Une réouverture retire de l'ensemble fermé les sommets effectivement ajoutés. -/
theorem reopened_child_not_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphReopen G h s t e remaining children)
    (child : SearchEntry V) (hc : child ∈ children) : child.vertex ∉ t.closed := by
  rw [hexp.2.2.2.2.2.2]
  simp only [Set.mem_ofPred_eq, not_and]
  intro _ h
  exact h child hc rfl

/-- Si la frontière est vide, aucune entrée ne peut être sélectionnée. -/
theorem no_selection_of_empty (h : V → NNReal) (s : SearchState V)
    (empty : s.openEntries = []) (e : SearchEntry V) : ¬ Selected h s e := by
  intro he
  have hm := he.1
  rw [empty] at hm
  simp at hm

/-- Une frontière vide ne permet pas non plus un arrêt sur le but. -/
theorem no_finish_of_empty (goal : V) (h : V → NNReal) (s t : SearchState V)
    (empty : s.openEntries = []) (e : SearchEntry V) : ¬ Finish goal h s t e := by
  intro hf
  exact no_selection_of_empty h s empty e hf.2.1

/-- Une frontière vide n'autorise aucune transition de recherche. -/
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

/-- L'arrêt sur le but préserve effectivement l'entrée sélectionnée. -/
theorem finish_returns_selected (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    Selected h s e ∧ e.vertex = goal ∧ t.result = some e := by
  exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩

/-- Après un arrêt sur le but, aucune nouvelle étape n'est possible. -/
theorem finish_is_terminal (policy : SearchPolicy) (G : WeightedGraph V)
    (goal : V) (h : V → NNReal) (s t : SearchState V)
    (e : SearchEntry V) (hf : Finish goal h s t e) :
    ¬ ∃ u, SearchStep policy G goal h t u := by
  rintro ⟨u, hu⟩
  have hn := step_requires_no_result policy G goal h t u hu
  rw [hf.2.2.2.2.2] at hn
  contradiction

/-- Le sommet sélectionné a une priorité inférieure à toute entrée présente. -/
theorem selected_le (h : V → NNReal) (s : SearchState V) (e other : SearchEntry V)
    (he : Selected h s e) (ho : other ∈ s.openEntries) :
    e.cost + h e.vertex ≤ other.cost + h other.vertex :=
  he.2 other ho

/-- Si départ et but coïncident, la recherche peut s'arrêter immédiatement. -/
theorem initial_goal_step (G : WeightedGraph V) (start : V) (h : V → NNReal) :
    SearchStep .tree G start h (InitialState start)
      ⟨[⟨start, [start], 0⟩], ∅, some ⟨start, [start], 0⟩⟩ := by
  apply SearchStep.finish ⟨start, [start], 0⟩
  · simp [Finish, InitialState, Selected]
  · simp [CanEnqueue]

/-- Si le départ possède un unique successeur, une étape arborescente le produit. -/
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

/-- Avec un unique arc sortant vers le but, une exécution atteint ce but au coût de l'arc. -/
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

/-- Témoins : une frontière à deux priorités distinctes sélectionne le coût minimal. -/
example : Selected (fun _ : Bool => 0)
    ⟨[⟨false, [false], 2⟩, ⟨true, [true], 1⟩], ∅, none⟩ ⟨true, [true], 1⟩ := by
  norm_num [Selected]

/-- Contrôle négatif : l'entrée de coût supérieur n'est pas sélectionnable. -/
example : ¬ Selected (fun _ : Bool => 0)
    ⟨[⟨false, [false], 2⟩, ⟨true, [true], 1⟩], ∅, none⟩ ⟨false, [false], 2⟩ := by
  norm_num [Selected]

/-- La sélection utilise bien `g + h`, pas uniquement le coût accumulé `g`. -/
example : Selected (fun v : Bool => if v then 0 else 3)
    ⟨[⟨false, [false], 1⟩, ⟨true, [true], 2⟩], ∅, none⟩ ⟨true, [true], 2⟩ := by
  norm_num [Selected]

/-- Le plus petit `g` peut être refusé quand son heuristique est plus grande. -/
example : ¬ Selected (fun v : Bool => if v then 0 else 3)
    ⟨[⟨false, [false], 1⟩, ⟨true, [true], 2⟩], ∅, none⟩ ⟨false, [false], 1⟩ := by
  norm_num [Selected]

end Astar
