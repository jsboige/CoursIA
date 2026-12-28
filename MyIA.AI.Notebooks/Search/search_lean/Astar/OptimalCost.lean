import Mathlib
import Astar.Graph
import Astar.Heuristic
import Astar.Optimality

/-!
# Astar.OptimalCost — le coût optimal, construit et atteint

Le « coût optimal » de `start` à `goal` est défini ici comme la borne inférieure des
coûts des chemins **valides** allant de `start` à `goal` (`optimalCost`), et non plus
comme une fonction abstraite `hStar` soumise à la seule hypothèse d'être une borne
inférieure (`IsTrueRemainingCost`). La distinction est substantielle (#34880) : toute
fonction minorant les coûts de chemins vérifie `IsTrueRemainingCost` — la fonction
nulle, par exemple — sans être pour autant le coût d'un chemin.

**Existence.** Dans `ℝ≥0`, la borne inférieure existe toujours. Quand le but est
inatteignable (`¬ Reaches G start goal`), elle vaut `0` par convention : ce n'est pas le
coût d'un chemin.

**Atteinte.** Quand le but est atteignable et le type des sommets fini, la borne
inférieure est le coût d'un chemin valide (`exists_optimal_pathFrom`). L'argument tient
en deux pas, et le premier vaut pour tout type de sommets :

1. tout chemin valide est dominé par un chemin valide **sans répétition**, de coût
   inférieur ou égal (`exists_nodup_pathFrom`) : supprimer une boucle ne coûte rien, les
   poids étant non-négatifs ;
2. sur un type fini, les chemins sans répétition sont en nombre fini, donc parmi leurs
   coûts il en est un plus petit.

**Suffixe optimal** (`optimal_suffix_le`) : dans un chemin valide passant par `x`,
remplacer le suffixe qui part de `x` par un suffixe de coût optimal ne peut
qu'améliorer.

Rien ici ne parle de l'**algorithme** de A* : `optimalCost` est la quantité qu'une
recherche correcte doit trouver, pas ce qu'elle trouve.
-/

namespace Astar

variable {V : Type*}

/-- `Reaches G start goal` : il existe un chemin valide de `start` à `goal`. -/
def Reaches (G : WeightedGraph V) (start goal : V) : Prop :=
  ∃ p : Path V, PathFrom (G := G) start goal p

/-- Ensemble des coûts des chemins valides de `start` à `goal`. -/
def pathCostSet (G : WeightedGraph V) (start goal : V) : Set NNReal :=
  {c | ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = c}

/-- **Coût optimal** de `start` à `goal` : borne inférieure des coûts des chemins
    valides. Elle existe toujours dans `ℝ≥0`, et vaut `0` quand le but est inatteignable
    — par convention, pas parce qu'un chemin y mène. -/
noncomputable def optimalCost (G : WeightedGraph V) (start goal : V) : NNReal :=
  sInf (pathCostSet G start goal)

section

variable {G : WeightedGraph V}

/-- Condition d'appartenance à `pathCostSet`. -/
theorem mem_pathCostSet {start goal : V} {c : NNReal} :
    c ∈ pathCostSet G start goal ↔
      ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = c :=
  Iff.rfl

/-- Le but est atteignable exactement quand l'ensemble des coûts de ses chemins est
    non vide. -/
theorem pathCostSet_nonempty_iff {start goal : V} :
    (pathCostSet G start goal).Nonempty ↔ Reaches G start goal := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, -⟩ := mem_pathCostSet.mp hc
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨pathCost G p, mem_pathCostSet.mpr ⟨p, hp, rfl⟩⟩

/-- Tout chemin valide de `start` à `goal` coûte au moins le coût optimal. -/
theorem optimalCost_le {start goal : V} {p : Path V} (hp : PathFrom (G := G) start goal p) :
    optimalCost G start goal ≤ pathCost G p :=
  csInf_le' (mem_pathCostSet.mpr ⟨p, hp, rfl⟩)

/-- Une quantité minorant le coût de tout chemin valide de `start` à `goal` est au plus
    le coût optimal — pourvu que le but soit atteignable : sinon le coût optimal vaut
    `0`, et une quantité positive ne le minore pas. -/
theorem le_optimalCost {start goal : V} (hr : Reaches G start goal) {c : NNReal}
    (h : ∀ p : Path V, PathFrom (G := G) start goal p → c ≤ pathCost G p) :
    c ≤ optimalCost G start goal := by
  apply (le_csInf_iff'' (pathCostSet_nonempty_iff.mpr hr)).mpr
  rintro c' hc'
  obtain ⟨p, hp, rfl⟩ := mem_pathCostSet.mp hc'
  exact h p hp

/-- Caractérisation : une fonction est une borne inférieure des coûts de chemins
    exactement quand elle minore le coût optimal de tout départ d'où le but est
    atteignable. -/
theorem isTrueRemainingCost_iff {hStar : V → NNReal} {goal : V} :
    IsTrueRemainingCost G hStar goal ↔ ∀ start : V, Reaches G start goal →
      hStar start ≤ optimalCost G start goal := by
  constructor
  · intro h start hr
    exact le_optimalCost hr (fun p hp => h start p hp)
  · intro h start p hp
    exact le_trans (h start ⟨p, hp⟩) (optimalCost_le hp)

/-- Le coût optimal est une borne inférieure des coûts de chemins. -/
theorem optimalCost_isTrueRemainingCost (goal : V) :
    IsTrueRemainingCost G (fun n => optimalCost G n goal) goal :=
  fun _ _ hp => optimalCost_le hp

/-- **Une borne inférieure arbitraire n'est pas un coût.** La fonction nulle vérifie
    `IsTrueRemainingCost`, quel que soit le graphe : cette hypothèse seule ne dit rien
    du coût pour atteindre le but (comparer avec `optimalCost`). -/
theorem zero_isTrueRemainingCost (goal : V) :
    IsTrueRemainingCost G (fun _ => (0 : NNReal)) goal :=
  fun _ _ _ => zero_le

/-- Le coût optimal pour rester sur place est nul. -/
theorem optimalCost_self (start : V) : optimalCost G start start = 0 :=
  le_antisymm (optimalCost_le (show PathFrom (G := G) start start [start] from
    ⟨List.cons_ne_nil _ _, rfl, rfl, isValidPath_singleton start⟩))
    (zero_le : (0 : NNReal) ≤ optimalCost G start start)

/-- But inatteignable : le coût optimal vaut `0`, par convention. Aucun chemin n'a ce
    coût pour autant. -/
theorem optimalCost_eq_zero_of_not_reaches {start goal : V} (h : ¬ Reaches G start goal) :
    optimalCost G start goal = 0 := by
  have he : pathCostSet G start goal = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨p, hp, -⟩ := mem_pathCostSet.mp hc
    exact h ⟨p, hp⟩
  show sInf (pathCostSet G start goal) = 0
  rw [he]
  simp

/-! ## Suppression des boucles -/

/-- Un chemin qui repasse par un sommet s'écrit `l₁ ++ a :: l₃ ++ a :: l₄` : un premier
    passage par `a`, la boucle `a :: l₃`, puis un second passage par `a`. -/
theorem exists_repeat_of_not_nodup {p : Path V} (h : ¬ p.Nodup) :
    ∃ (l₁ : Path V) (a : V) (l₃ l₄ : Path V), p = l₁ ++ a :: l₃ ++ a :: l₄ := by
  induction p with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.nodup_cons, not_and_or, not_not] at h
    rcases h with hmem | hnd
    · obtain ⟨s, t', rfl⟩ := List.append_of_mem hmem
      exact ⟨[], x, s, t', rfl⟩
    · obtain ⟨l₁, a, l₃, l₄, rfl⟩ := ih hnd
      exact ⟨x :: l₁, a, l₃, l₄, rfl⟩

/-- Supprimer une boucle : si `l₁ ++ a :: l₃ ++ a :: l₄` est un chemin valide de `start`
    à `goal`, le chemin `l₁ ++ a :: l₄`, où la boucle `a :: l₃` est retirée, en est un
    de coût inférieur ou égal, strictement plus court. -/
theorem exists_shorter_pathFrom {l₁ l₃ l₄ : Path V} {a start goal : V}
    (hp : PathFrom (G := G) start goal (l₁ ++ a :: l₃ ++ a :: l₄)) :
    ∃ q : Path V, PathFrom (G := G) start goal q ∧
      q.length < (l₁ ++ a :: l₃ ++ a :: l₄).length ∧
      pathCost G q ≤ pathCost G (l₁ ++ a :: l₃ ++ a :: l₄) := by
  have hvalid : IsValidPath G ((l₁ ++ a :: l₃) ++ (a :: l₄)) := hp.valid
  have hL : IsValidPath G (l₁ ++ a :: l₃) := hvalid.of_append_left
  have hR : IsValidPath G (a :: l₄) :=
    IsValidPath.of_append_right (l₁ ++ a :: l₃) (a :: l₄) hvalid (List.cons_ne_nil _ _)
  have hl₁ : IsValidPath G l₁ := hL.of_append_left
  have hj : ∀ x y : V, l₁.getLast? = some x → (a :: l₄).head? = some y → G.HasArc x y := by
    intro x y hx hy
    rw [← Option.some.inj hy]
    exact hL.last_arc x hx
  have hlast : (l₁ ++ a :: l₄).getLast? = some goal := by
    have ht := hp.getLast?
    rw [List.getLast?_append_of_ne_nil (l₁ ++ a :: l₃) (List.cons_ne_nil _ _)] at ht
    rw [List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil _ _)]
    exact ht
  have hj : ∀ x y : V, l₁.getLast? = some x → (a :: l₄).head? = some y → G.HasArc x y := by
    intro x y hx hy
    rw [← Option.some.inj hy]
    exact hL.last_arc x hx
  have hq : PathFrom (G := G) start goal (l₁ ++ a :: l₄) := by
    have hh := hp.head?
    refine ⟨by simp, ?_, hlast, IsValidPath.append l₁ (a :: l₄) hl₁ hR hj⟩
    · cases l₁ with
      | nil => simpa using hh
      | cons y t =>
        rw [List.head?_append_of_ne_nil (y :: t) (List.cons_ne_nil _ _)]
        rw [List.head?_append_of_ne_nil (y :: t ++ a :: l₃) (List.cons_ne_nil _ _)] at hh
        rwa [List.head?_append_of_ne_nil (y :: t) (List.cons_ne_nil _ _)] at hh
  refine ⟨l₁ ++ a :: l₄, hq, ?_, pathCost_remove_loop l₁ l₃ l₄ a⟩
  simp only [List.length_append, List.length_cons]
  omega

/-- **Suppression des boucles.** Tout chemin valide de `start` à `goal` est dominé par
    un chemin valide **sans répétition** de `start` à `goal`, de coût inférieur ou
    égal. Aucune hypothèse de finitude : on ne fait que retirer des boucles. -/
theorem exists_nodup_pathFrom {p : Path V} {start goal : V} (hp : PathFrom (G := G) start goal p) :
    ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q ≤ pathCost G p := by
  have aux : ∀ (n : ℕ) (p : Path V), p.length ≤ n → ∀ (start goal : V),
      PathFrom (G := G) start goal p →
      ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q ≤ pathCost G p := by
    intro n
    induction n with
    | zero =>
        intro p hlen start goal hp
        exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)) hp.1
    | succ n ih =>
        intro p hlen start goal hp
        by_cases hnd : p.Nodup
        · exact ⟨p, hnd, hp, le_rfl⟩
        · obtain ⟨l₁, a, l₃, l₄, rfl⟩ := exists_repeat_of_not_nodup hnd
          obtain ⟨q, hq, hqlen, hle⟩ := exists_shorter_pathFrom hp
          have hlen' : q.length < n + 1 := by
            simp only [List.length_append, List.length_cons] at hlen hqlen ⊢
            omega
          obtain ⟨q₁, hq₁nd, hq₁, hq₁le⟩ := ih q (Nat.le_of_lt_succ hlen') start goal hq
          exact ⟨q₁, hq₁nd, hq₁, le_trans hq₁le hle⟩
  exact aux p.length p (Nat.le_refl p.length) start goal hp

/-- **Le coût optimal est atteint** quand le type des sommets est fini et le but
    atteignable : un chemin valide de `start` à `goal` coûte exactement `optimalCost`.
    Sans finitude, une borne inférieure de `ℝ≥0` peut ne pas être atteinte. -/
theorem exists_optimal_pathFrom [Fintype V] {start goal : V} (hr : Reaches G start goal) :
    ∃ p : Path V, PathFrom (G := G) start goal p ∧ pathCost G p = optimalCost G start goal := by
  classical
  set nodupCosts : Set NNReal :=
    {c | ∃ q : Path V, q.Nodup ∧ PathFrom (G := G) start goal q ∧ pathCost G q = c} with hnodup
  have hfin : nodupCosts.Finite := by
    have hsub : nodupCosts ⊆
        (fun q : { l : Path V // l.Nodup } => pathCost G (q : Path V)) '' Set.univ := by
      rw [hnodup]
      intro c hc
      obtain ⟨q, hqnd, _, rfl⟩ := hc
      exact ⟨⟨q, hqnd⟩, Set.mem_univ _, rfl⟩
    exact Set.Finite.subset (Set.Finite.image _ Set.finite_univ) hsub
  have hne : nodupCosts.Nonempty := by
    obtain ⟨p, hp⟩ := hr
    obtain ⟨q, hqnd, hq, _⟩ := exists_nodup_pathFrom hp
    exact ⟨pathCost G q, q, hqnd, hq, rfl⟩
  obtain ⟨q, hqnd, hq, hmin⟩ := hne.csInf_mem hfin
  have hle : pathCost G q ≤ optimalCost G start goal := by
    apply (le_csInf_iff'' (pathCostSet_nonempty_iff.mpr hr)).mpr
    intro c hc
    obtain ⟨p, hp, rfl⟩ := mem_pathCostSet.mp hc
    obtain ⟨q', hq'nd, hq', hq'le⟩ := exists_nodup_pathFrom hp
    have hmem : pathCost G q' ∈ nodupCosts := ⟨q', hq'nd, hq', rfl⟩
    have hinf := csInf_le' hmem
    linarith
  exact ⟨q, hq, le_antisymm hle (optimalCost_le hq)⟩

/-- **Suffixe optimal.** Dans un chemin valide `pre ++ x :: suf` allant au but,
    remplacer le suffixe `x :: suf` par un suffixe de coût optimal depuis `x` ne peut
    qu'améliorer : `pathCost pre + optimalCost x goal ≤ pathCost (pre ++ x :: suf)`. -/
theorem optimal_suffix_le {start goal x : V} {pre suf : Path V}
    (hp : PathFrom (G := G) start goal (pre ++ x :: suf)) :
    pathCost G pre + optimalCost G x goal ≤ pathCost G (pre ++ x :: suf) := by
  have hsub : PathFrom (G := G) x goal (x :: suf) :=
    PathFrom.of_append_right pre (x :: suf) (List.cons_ne_nil _ _) hp
  have hle := optimalCost_le hsub
  have hle2 := pathCost_append_le (G := G) pre (x :: suf)
  linarith

end

end Astar
