/-!
# DemiTour — le demi-pas impose un sens

Preuve en deux lignes de la graine M10 de #30001, pour le carnet
`ANALYSE-12`. Une permutation `l` des pages `0, …, T - 1` d'un cycle et des
deplacements entiers `d[i]` mesures modulo `T` : la somme des deplacements
est un multiple de `T`. En effet, la somme des cibles `l[i]` vaut celle des
sources `i` (une permutation ne change pas la somme), donc la somme des
residus `d[i] - (l[i] - i)` vaut celle des deplacements, modulo `T`.

Corollaire : si les repères tombent **entre** les pages, chaque page vise
une position impaire `2i + 1` en unites de demi-pas. Le total tourne
alors vaut exactement `T` demi-pas, jamais `0` : l'immobilite est
impossible. Les deux seules affectations a demi-pas pur (toutes les pages
a `+1/2`, ou toutes a `-1/2`) tournent donc toutes les deux.

Preuve noyau seul : aucune dependance Mathlib, `List` et `Int` du noyau
suffisent. Le comptage des affectations rester-ou-voisin (nombres de
Lucas plus deux) est mesure par le carnet, pas prouve ici : il demande
une recurrence, pas cette congruence.
-/

set_option autoImplicit false

/-- Somme des écarts entre deux listes, en marchant les deux en parallèle.
Si une liste est plus courte, l'écart s'arrête à la fin de la plus courte. -/
def somme_ecarts : List Nat → List Nat → Int
  | [], [] => 0
  | a :: as, b :: bs => (a : Int) - b + somme_ecarts as bs
  | _, _ => 0

/-- Une permutation ne change pas la somme d'une liste. -/
theorem List.Perm.sum_eq_int {l₁ l₂ : List Int} (h : List.Perm l₁ l₂) :
    l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b l =>
      rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
      omega
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]

/-- La somme des écarts vaut la difference des sommes, quand les listes
ont la même longueur. -/
theorem somme_ecarts_eq {l₁ l₂ : List Nat} (h : l₁.length = l₂.length) :
    somme_ecarts l₁ l₂ = (l₁.map (fun n : Nat => (n : Int))).sum - (l₂.map (fun n : Nat => (n : Int))).sum := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons b bs => simp at h
  | cons a as ih =>
      cases l₂ with
      | nil => simp at h
      | cons b bs =>
          have h' : as.length = bs.length := by
            have h1 := h
            simp only [List.length_cons] at h1
            omega
          rw [show somme_ecarts (a :: as) (b :: bs)
                = (a : Int) - b + somme_ecarts as bs from rfl,
              List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih h']
          omega

/-- Pour deux listes permutées, la somme des écarts est nulle : c'est le
premier maillon de la preuve en deux lignes. -/
theorem perm_somme_ecarts_zero {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) :
    somme_ecarts l₁ l₂ = 0 := by
  rw [somme_ecarts_eq (List.Perm.length_eq h),
      List.Perm.sum_eq_int (List.Perm.map (fun n : Nat => (n : Int)) h)]
  exact Int.sub_self _

/-- Somme des résidus `d[i] - (l[i] - i)`, en marchant trois listes en
parallèle : les déplacements, les cibles et les positions sources. -/
def somme_residus : List Int → List Nat → List Nat → Int
  | [], [], [] => 0
  | d :: ds, l :: ls, i :: is => (d - ((l : Int) - i)) + somme_residus ds ls is
  | _, _, _ => 0

theorem somme_residus_eq (d : List Int) (l : List Nat) (is : List Nat)
    (h : d.length = l.length ∧ l.length = is.length) :
    somme_residus d l is = List.sum d - somme_ecarts l is := by
  induction d generalizing l is with
  | nil =>
      cases l with
      | nil => cases is with
        | nil => rfl
        | cons i is => simp at h
      | cons l ls => simp at h
  | cons d ds ih =>
      cases l with
      | nil => simp at h
      | cons l ls =>
          cases is with
          | nil => simp at h
          | cons i is =>
              have h' : ds.length = ls.length ∧ ls.length = is.length := by
                obtain ⟨h1, h2⟩ := h
                simp only [List.length_cons] at h1 h2 ⊢
                omega
              rw [show somme_residus (d :: ds) (l :: ls) (i :: is)
                    = (d - ((l : Int) - i)) + somme_residus ds ls is from rfl,
                  show somme_ecarts (l :: ls) (i :: is)
                    = (l : Int) - i + somme_ecarts ls is from rfl,
                  List.sum_cons, ih ls is h']
              omega

/-- Si chaque déplacement est congruent à l'écart cible moins source,
modulo `T`, alors la somme des résidus est divisible par `T`. -/
theorem dvd_somme_residus (T : Nat) (d : List Int) (l : List Nat) (is : List Nat)
    (h : d.length = l.length ∧ l.length = is.length)
    (hcong : ∀ i (hdi : i < d.length) (hli : i < l.length) (his : i < is.length),
        d[i]'hdi % (T : Int) = ((l[i]'hli : Int) - is[i]'his) % (T : Int)) :
    (T : Int) ∣ somme_residus d l is := by
  induction d generalizing l is with
  | nil =>
      cases l with
      | nil => cases is with
        | nil => simp [somme_residus]
        | cons i is => simp at h
      | cons l ls => simp at h
  | cons d ds ih =>
      cases l with
      | nil => simp at h
      | cons l ls =>
          cases is with
          | nil => simp at h
          | cons i is =>
              have h' : ds.length = ls.length ∧ ls.length = is.length := by
                obtain ⟨h1, h2⟩ := h
                simp only [List.length_cons] at h1 h2 ⊢
                omega
              have hhead : (T : Int) ∣ (d - ((l : Int) - i)) := by
                have h0 := hcong 0 (by simp) (by simp) (by simp)
                rw [List.getElem_cons_zero, List.getElem_cons_zero,
                    List.getElem_cons_zero] at h0
                rw [Int.dvd_iff_emod_eq_zero]
                exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h0
              have htail : (T : Int) ∣ somme_residus ds ls is := by
                apply ih ls is h'
                intro i hdi hli his
                have h1 := hcong (i + 1) (by simpa using hdi)
                  (by simpa using hli) (by simpa using his)
                rwa [List.getElem_cons_succ, List.getElem_cons_succ,
                  List.getElem_cons_succ] at h1
              rw [show somme_residus (d :: ds) (l :: ls) (i :: is)
                    = (d - ((l : Int) - i)) + somme_residus ds ls is from rfl]
              exact Int.dvd_add hhead htail

/-- **Théorème principal.** Pour une permutation `l` des pages `0, …, T - 1`
et des déplacements `d[i]` congruents à `l[i] - i` modulo `T`, la somme
des déplacements est un multiple de `T`. -/
theorem perm_deplacements_multiple (T : Nat) (_hT : 0 < T) (l : List Nat)
    (hl : List.Perm l (List.range T)) (d : List Int) (hd : l.length = d.length)
    (hcong : ∀ i (hdi : i < d.length) (hli : i < l.length),
        d[i]'hdi % (T : Int) = ((l[i]'hli : Int) - i) % (T : Int)) :
    (T : Int) ∣ List.sum d := by
  have hl' : l.length = T := by rw [List.Perm.length_eq hl, List.length_range]
  have hlen : d.length = l.length ∧ l.length = (List.range T).length :=
    ⟨by rw [hd], by rw [List.length_range, hl']⟩
  have hcong' : ∀ i (hdi : i < d.length) (hli : i < l.length)
      (his : i < (List.range T).length),
      d[i]'hdi % (T : Int) = ((l[i]'hli : Int) - (List.range T)[i]'his) % (T : Int) := by
    intro i hdi hli his
    rw [List.getElem_range]
    exact hcong i hdi hli
  have hdvd := dvd_somme_residus T d l (List.range T) hlen hcong'
  rw [somme_residus_eq d l (List.range T) hlen, perm_somme_ecarts_zero hl] at hdvd
  simpa using hdvd

/-- Somme des impairs `2i + 1` moins somme des doubles `2i`, sur
`List.range T` : la différence vaut `T`. -/
theorem somme_impairs_moins_doubles (T : Nat) :
    ((List.range T).map (fun i => 2 * i + 1) |>.map (fun n : Nat => (n : Int))).sum
      - ((List.range T).map (fun i => 2 * i) |>.map (fun n : Nat => (n : Int))).sum = (T : Int) := by
  induction T with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.map_append,
          List.map_append, List.sum_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-- **Le demi-pas.** Chaque page vise une position impaire `2i + 1` (en
unités de demi-pas) : le total tourne vaut exactement `T` demi-pas,
jamais zéro. L'immobilité est impossible quand les repères tombent
entre les pages. -/
theorem demi_pas_total (T : Nat) (_hT : 0 < T) (l : List Nat)
    (hl : List.Perm l ((List.range T).map (fun i => 2 * i + 1))) :
    somme_ecarts l ((List.range T).map (fun i => 2 * i)) = (T : Int) := by
  have hlen : l.length = ((List.range T).map (fun i => 2 * i)).length := by
    rw [List.Perm.length_eq hl, List.length_map, List.length_map]
  rw [somme_ecarts_eq hlen,
      List.Perm.sum_eq_int (List.Perm.map (fun n : Nat => (n : Int)) hl)]
  exact somme_impairs_moins_doubles T

/-- Corollaire immédiat : le total tourne du demi-pas n'est jamais nul. -/
theorem demi_pas_nonzero (T : Nat) (_hT : 0 < T) (l : List Nat)
    (hl : List.Perm l ((List.range T).map (fun i => 2 * i + 1))) :
    somme_ecarts l ((List.range T).map (fun i => 2 * i)) ≠ 0 := by
  rw [demi_pas_total T _hT l hl]
  omega

/-- Témoin calculé par le noyau : une permutation de `List.range 3`
a une somme d'écarts nulle. -/
example : somme_ecarts [1, 2, 0] (List.range 3) = 0 := by decide

/-- Témoin calculé par le noyau : le demi-pas sur trois pages tourne
de `3` demi-pas. -/
example : somme_ecarts [1, 3, 5] ((List.range 3).map (fun i => 2 * i)) = 3 := by
  decide
