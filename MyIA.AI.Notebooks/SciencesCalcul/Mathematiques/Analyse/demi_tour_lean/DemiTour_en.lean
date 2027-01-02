/-!
# DemiTour — the half-step imposes a direction

The two-line proof of grain M10 of #30001, for the `ANALYSE-12` notebook.
A permutation `l` of the pages `0, …, T - 1` of a cycle and integer
displacements `d[i]` measured modulo `T`: the sum of the displacements
is a multiple of `T`. Indeed, the sum of the targets `l[i]` equals that
of the sources `i` (a permutation does not change the sum), so the sum
of the residues `d[i] - (l[i] - i)` equals that of the displacements,
modulo `T`.

Corollary: if the marks fall **between** the pages, each page aims at an
odd position `2i + 1` in half-step units. The total turning then equals
exactly `T` half-steps, never `0`: immobility is impossible. The two
only pure half-step assignments (all pages at `+1/2`, or all at `-1/2`)
therefore both turn.

Kernel-only proof: no Mathlib dependency, the kernel's `List` and `Int`
suffice. The counting of stay-or-neighbour assignments (Lucas numbers
plus two) is measured by the notebook, not proved here: it needs a
recurrence, not this congruence.
-/

set_option autoImplicit false

/-- Sum of the differences between two lists, walking both in parallel.
If one list is shorter, the sum stops at the end of the shorter one. -/
def somme_ecarts : List Nat → List Nat → Int
  | [], [] => 0
  | a :: as, b :: bs => (a : Int) - b + somme_ecarts as bs
  | _, _ => 0

/-- A permutation does not change the sum of a list. -/
theorem List.Perm.sum_eq_int {l₁ l₂ : List Int} (h : List.Perm l₁ l₂) :
    l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b l =>
      rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons]
      omega
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The sum of the differences equals the difference of the sums, when
the lists have the same length. -/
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

/-- For two permuted lists, the sum of the differences is zero: this is
the first link of the two-line proof. -/
theorem perm_somme_ecarts_zero {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) :
    somme_ecarts l₁ l₂ = 0 := by
  rw [somme_ecarts_eq (List.Perm.length_eq h),
      List.Perm.sum_eq_int (List.Perm.map (fun n : Nat => (n : Int)) h)]
  exact Int.sub_self _

/-- Sum of the residues `d[i] - (l[i] - i)`, walking three lists in
parallel: the displacements, the targets and the source positions. -/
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

/-- If each displacement is congruent to the target-minus-source
difference, modulo `T`, then the sum of the residues is divisible by `T`. -/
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

/-- **Main theorem.** For a permutation `l` of the pages `0, …, T - 1`
and displacements `d[i]` congruent to `l[i] - i` modulo `T`, the sum
of the displacements is a multiple of `T`. -/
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

/-- Sum of the odds `2i + 1` minus the sum of the doubles `2i`, over
`List.range T`: the difference equals `T`. -/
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

/-- **The half-step.** Each page aims at an odd position `2i + 1` (in
half-step units): the total turning equals exactly `T` half-steps,
never zero. Immobility is impossible when the marks fall between the
pages. -/
theorem demi_pas_total (T : Nat) (_hT : 0 < T) (l : List Nat)
    (hl : List.Perm l ((List.range T).map (fun i => 2 * i + 1))) :
    somme_ecarts l ((List.range T).map (fun i => 2 * i)) = (T : Int) := by
  have hlen : l.length = ((List.range T).map (fun i => 2 * i)).length := by
    rw [List.Perm.length_eq hl, List.length_map, List.length_map]
  rw [somme_ecarts_eq hlen,
      List.Perm.sum_eq_int (List.Perm.map (fun n : Nat => (n : Int)) hl)]
  exact somme_impairs_moins_doubles T

/-- Immediate corollary: the half-step total turning is never zero. -/
theorem demi_pas_nonzero (T : Nat) (_hT : 0 < T) (l : List Nat)
    (hl : List.Perm l ((List.range T).map (fun i => 2 * i + 1))) :
    somme_ecarts l ((List.range T).map (fun i => 2 * i)) ≠ 0 := by
  rw [demi_pas_total T _hT l hl]
  omega

/-- Witness computed by the kernel: a permutation of `List.range 3`
has a zero sum of differences. -/
example : somme_ecarts [1, 2, 0] (List.range 3) = 0 := by decide

/-- Witness computed by the kernel: the half-step over three pages
turns by `3` half-steps. -/
example : somme_ecarts [1, 3, 5] ((List.range 3).map (fun i => 2 * i)) = 3 := by
  decide
