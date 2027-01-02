import Astar.SearchState

/-!
# Astar.Termination — terminaison de la recherche sans réouverture

Sur un type de sommets fini, la variante `graphNoReopen` de la recherche
relationnelle (`Astar.SearchState`) **termine** : chaque transition strictement
diminue une mesure lexicographique, donc aucune exécution infinie n'existe.

La mesure, dans l'ordre de priorité, est :

1. l'**indicateur d'arrêt** : `1` tant que l'état n'a pas de résultat, `0`
   sinon. Un arrêt sur le but passe de `1` à `0` et ne fait plus de transition ;
2. le **déficit de fermeture**, `Nat.card V - s.closed.ncard` : chaque expansion
   ferme un sommet nouveau (`CanEnqueue` interdit de traiter un sommet déjà
   fermé), donc le déficit diminue strictement ;
3. la **longueur de la frontière** : un rejet d'un sommet déjà fermé retire
   exactement une entrée sans en ajouter, donc la longueur diminue strictement.

La mesure décroît strictement pour les trois formes de transition
(`finish`, `expand`, `discardClosed`) ; la bien-fondedness de `SearchStep`
s'en déduit par image inverse sur l'ordre lexicographique de `ℕ`.

Ce module ne prouve ni la complétude, ni l'optimalité d'une exécution. La
terminaison n'est pas démontrée pour les variantes `tree` (la frontière peut
croître sans bornes) et `graphReopen` (la réouverture retire des sommets de
l'ensemble fermé, donc le déficit peut remonter).
-/

namespace Astar

variable {V : Type*} [Fintype V]

/-- Indicateur d'arrêt : `1` si l'état n'a pas encore de résultat, `0` sinon. -/
def ResultPhase (s : SearchState V) : ℕ := if s.result = none then 1 else 0

/-- Déficit de fermeture : nombre de sommets du type qui ne sont pas encore
    fermés. -/
noncomputable def ClosedDeficit (s : SearchState V) : ℕ := Nat.card V - s.closed.ncard

/-- Mesure lexicographique d'une étape de recherche sans réouverture :
    (indicateur d'arrêt, déficit de fermeture, longueur de la frontière). -/
noncomputable def NoReopenMeasure (s : SearchState V) : ℕ × (ℕ × ℕ) :=
  (ResultPhase s, (ClosedDeficit s, s.openEntries.length))

omit [Fintype V] in
/-- Sans réouverture, l'ensemble fermé d'après une expansion est l'ensemble
    fermé précédent auquel le sommet traité vient d'être ajouté. -/
theorem expansion_noReopen_closed (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children) :
    t.closed = insert e.vertex s.closed := by
  simpa using hexp.2.2.2.2.2.2

/-- Sans réouverture, chaque expansion augmente strictement le nombre de
    sommets fermés. -/
theorem expansion_noReopen_closed_card (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (hne : e.vertex ∉ s.closed) :
    t.closed.ncard = s.closed.ncard + 1 := by
  rw [expansion_noReopen_closed G h s t e remaining children hexp,
    Set.ncard_insert_of_notMem hne]

/-- Sans réouverture, chaque expansion diminue strictement le déficit de
    fermeture. -/
theorem expansion_noReopen_deficit_lt (G : WeightedGraph V) (h : V → NNReal)
    (s t : SearchState V) (e : SearchEntry V) (remaining children : List (SearchEntry V))
    (hexp : Expansion .graphNoReopen G h s t e remaining children)
    (hne : e.vertex ∉ s.closed) :
    ClosedDeficit t < ClosedDeficit s := by
  have hcard : t.closed.ncard = s.closed.ncard + 1 :=
    expansion_noReopen_closed_card G h s t e remaining children hexp hne
  have hle : s.closed.ncard + 1 ≤ Nat.card V := by
    have h := Set.ncard_le_card (insert e.vertex s.closed)
    rw [Set.ncard_insert_of_notMem hne] at h
    exact h
  unfold ClosedDeficit
  rw [hcard]
  omega

omit [Fintype V] in
/-- Un rejet d'un sommet fermé retire exactement une entrée de la frontière. -/
theorem discardClosed_frontier_length_lt (e : SearchEntry V)
    (remaining : List (SearchEntry V)) (s t : SearchState V)
    (remove : s.openEntries.Perm (e :: remaining)) (openEq : t.openEntries = remaining) :
    t.openEntries.length < s.openEntries.length := by
  have hlen := remove.length_eq
  rw [openEq]
  simp at hlen
  omega

/-- Chaque transition de la recherche sans réouverture strictement diminue la
    mesure lexicographique. -/
theorem noReopen_step_measure_decreases (G : WeightedGraph V) (goal : V) (h : V → NNReal)
    (s t : SearchState V) (hs : SearchStep .graphNoReopen G goal h s t) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (NoReopenMeasure t) (NoReopenMeasure s) := by
  cases hs with
  | finish e hf allowed =>
    have hs : ResultPhase s = 1 := by simp [ResultPhase, hf.1]
    have ht : ResultPhase t = 0 := by simp [ResultPhase, hf.2.2.2.2.2]
    unfold NoReopenMeasure
    rw [hs, ht]
    exact Prod.Lex.left _ _ (by norm_num)
  | expand e remaining children notGoal allowed hexp treeComplete noReopenComplete reopenComplete =>
    have hne : e.vertex ∉ s.closed := by simpa [CanEnqueue] using allowed
    have hdef : ClosedDeficit t < ClosedDeficit s :=
      expansion_noReopen_deficit_lt G h s t e remaining children hexp hne
    have hs : ResultPhase s = 1 := by simp [ResultPhase, hexp.2.1]
    have ht : ResultPhase t = 1 := by simp [ResultPhase, hexp.2.2.2.2.2.1]
    unfold NoReopenMeasure
    rw [hs, ht]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hdef)
  | discardClosed e remaining noReopen closed pending remove openEq closedEq resultEq =>
    have hs : ResultPhase s = 1 := by simp [ResultPhase, pending]
    have ht : ResultPhase t = 1 := by simp [ResultPhase, resultEq]
    have hdef : ClosedDeficit t = ClosedDeficit s := by simp [ClosedDeficit, closedEq]
    have hlen : t.openEntries.length < s.openEntries.length :=
      discardClosed_frontier_length_lt e remaining s t remove openEq
    unfold NoReopenMeasure
    rw [hs, ht, hdef]
    exact Prod.Lex.right _ (Prod.Lex.right _ hlen)

/-- La relation de transition de la recherche sans réouverture, prise dans
    le sens inverse (successeur, prédécesseur), est bien-fondée : aucune
    exécution infinie n'existe, car la mesure diminue à chaque pas. -/
theorem wellFounded_noReopen_searchStep (G : WeightedGraph V) (goal : V) (h : V → NNReal) :
    WellFounded (fun t s => SearchStep .graphNoReopen G goal h s t) := by
  refine WellFounded.intro fun s => ?_
  have step : ∀ x : ℕ × (ℕ × ℕ),
      (∀ y, Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) y x →
        ∀ s, NoReopenMeasure s = y → Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s) →
      ∀ s, NoReopenMeasure s = x → Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s := by
    intro x ih s hs
    subst hs
    apply Acc.intro
    intro t ht
    exact ih (NoReopenMeasure t) (noReopen_step_measure_decreases G goal h s t ht) t rfl
  exact WellFounded.induction IsWellFounded.wf (NoReopenMeasure s) step s rfl

/-- Tout état de la recherche sans réouverture est accessible : il n'existe
    aucune chaîne infinie de transitions à partir de cet état. -/
theorem accessible_noReopen_searchStep (G : WeightedGraph V) (goal : V) (h : V → NNReal)
    (s : SearchState V) :
    Acc (fun t s => SearchStep .graphNoReopen G goal h s t) s := by
  cases wellFounded_noReopen_searchStep G goal h with
  | intro hacc => exact hacc s

/-- Témoin : sur un graphe sans arc, une expansion sans réouverture d'un
    unique état de frontière ferme le sommet traité. -/
example : SearchStep .graphNoReopen ⟨fun _ _ => none⟩ true (fun _ => 0)
    ⟨[⟨false, [false], 0⟩], ∅, none⟩ ⟨[], {false}, none⟩ := by
  refine SearchStep.expand ⟨false, [false], 0⟩ [] [] ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · simp [CanEnqueue]
  · simp [Expansion, Selected]
  · intro _ v hv
    obtain ⟨w, hw⟩ := hv
    dsimp only at hw
    cases hw
  · intro _ v hv _ _
    obtain ⟨w, hw⟩ := hv
    dsimp only at hw
    cases hw
  · intro hpol
    cases hpol

/-- Témoin : la mesure passe de `(1, (2, 1))` à `(1, (1, 0))` entre l'état
    initial sur `Bool` et l'état obtenu par la fermeture de `false`. -/
example : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (NoReopenMeasure (⟨[], {false}, none⟩ : SearchState Bool))
    (NoReopenMeasure (⟨[⟨false, [false], 0⟩], ∅, none⟩ : SearchState Bool)) := by
  simp [NoReopenMeasure, ResultPhase, ClosedDeficit]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ (by norm_num))

end Astar
