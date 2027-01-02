/-!
  Recherche dichotomique — preuve générale (VERIF-11, pli 3 / A3 de #32587).

  Noyau Lean seul, aucune dépendance Mathlib. `rechercheAux` parcourt
  l'intervalle `[lo, hi[` d'une liste triée et rend la **première**
  occurrence de la valeur cherchée, ou `none`. La spécification prouvée est
  forte : `some k` implique non seulement `xs[k] = x`, mais aussi qu'aucun
  indice strictement antérieur dans l'intervalle ne vaut `x`. C'est ce que
  la version naïve « renvoyer `mid` dès qu'on tombe sur `x` » ne garantit
  pas (exemple : `[1, 1, 1]`, où elle rend `1` au lieu de `0`).

  Hypothèses : `Triee xs` (tri croissant, égalités permises) et
  `hi ≤ xs.length` (l'intervalle reste dans la liste).
-/

/-- Tri croissant par adjacence : chaque élément est ≤ au suivant. -/
def Triee : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a ≤ b ∧ Triee (b :: xs)

/-- La queue d'une liste triée est triée. -/
theorem Triee_cons_tail {a : Int} {l : List Int} (h : Triee (a :: l)) : Triee l := by
  cases l with
  | nil => trivial
  | cons b xs => exact h.2

/-- La tête est ≤ tous les éléments suivants. -/
theorem head_le_get? : ∀ {x : Int} {xs : List Int}, Triee (x :: xs) →
    ∀ {k : Nat} {b : Int}, (x :: xs)[k]? = some b → x ≤ b
  | _, [], _, 0, b, hb => by
      rw [List.getElem?_cons_zero, Option.some.injEq] at hb; omega
  | _, [], _, k + 1, b, hb => by
      rw [List.getElem?_cons_succ] at hb; simp at hb
  | _, _ :: _, _, 0, b, hb => by
      rw [List.getElem?_cons_zero, Option.some.injEq] at hb; omega
  | x, y :: ys, h, k + 1, b, hb => by
      rw [List.getElem?_cons_succ] at hb
      have hxy := h.1
      have h2 := head_le_get? h.2 hb
      omega

/-- Monotonie par accès : un indice plus grand ne donne jamais une valeur
    plus petite. -/
theorem get?_mono {xs : List Int} (h : Triee xs) {i j : Nat} (hij : i ≤ j)
    {a b : Int} (hi : xs[i]? = some a) (hj : xs[j]? = some b) : a ≤ b := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hi
      rw [← hi]; exact head_le_get? h hj
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact ih (Triee_cons_tail h) (i := i) (j := j) (by omega)
          (by change xs[i]? = some a; exact hi)
          (by change xs[j]? = some b; exact hj)

/-- Tout indice strictement inférieur à la longueur donne une valeur. -/
theorem get?_some_of_lt {xs : List Int} {j : Nat} (hj : j < xs.length) :
    ∃ b, xs[j]? = some b := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨x, rfl⟩
    | succ j =>
      rw [List.getElem?_cons_succ]
      exact ih (by simpa using hj)

/-- Recherche dichotomique sur l'intervalle `[lo, hi[` (borne droite
    exclue). Quand la valeur est trouvée au milieu, on cherche encore à
    gauche : la première occurrence peut y être. -/
def rechercheAux (xs : List Int) (lo hi : Nat) (x : Int) : Option Nat :=
  if lo ≥ hi then none
  else
    let mid := lo + (hi - lo) / 2
    match xs[mid]? with
    | none => none
    | some v =>
      if v < x then rechercheAux xs (mid + 1) hi x
      else if v > x then rechercheAux xs lo mid x
      else
        match rechercheAux xs lo mid x with
        | some k => some k
        | none => some mid
termination_by hi - lo
decreasing_by all_goals omega

/-- Spécification forte, par induction forte sur la taille de l'intervalle. -/
theorem rechercheAux_spec : ∀ (n : Nat) (xs : List Int) (lo hi : Nat) (x : Int),
    hi - lo = n → Triee xs → hi ≤ xs.length →
    (rechercheAux xs lo hi x = some k →
      lo ≤ k ∧ k < hi ∧ xs[k]? = some x ∧
        ∀ j, lo ≤ j → j < k → xs[j]? ≠ some x) ∧
    (rechercheAux xs lo hi x = none →
      ∀ j, lo ≤ j → j < hi → xs[j]? ≠ some x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs lo hi x hn hTriee hlen
    by_cases hlt : lo < hi
    · have hmid : lo ≤ lo + (hi - lo) / 2 ∧ lo + (hi - lo) / 2 < hi := by omega
      rw [rechercheAux]
      simp only [ite_eq_right (by omega : ¬lo ≥ hi)]
      cases hmidval : xs[lo + (hi - lo) / 2]? with
      | none =>
        obtain ⟨b, hb⟩ := get?_some_of_lt (by omega : lo + (hi - lo) / 2 < xs.length)
        rw [hb] at hmidval
        simp at hmidval
      | some v =>
        by_cases hltv : v < x
        · have hspec := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega) xs
            (lo + (hi - lo) / 2 + 1) hi x rfl hTriee (by omega)
          simp only [ite_eq_left hltv] at *
          constructor
          · intro hcon
            obtain ⟨hk1, hk2, hk3, hk4⟩ := hspec.1 hcon
            refine ⟨?_, hk2, hk3, ?_⟩
            · omega
            · intro j hj1 hj2
              by_cases hjmid : j < lo + (hi - lo) / 2 + 1
              · intro hjx
                have hle := get?_mono hTriee (by omega : j ≤ lo + (hi - lo) / 2)
                  hjx (by rw [hmidval])
                omega
              · exact hk4 j (by omega) (by omega)
          · intro hcon j hj1 hj2
            by_cases hjmid : j < lo + (hi - lo) / 2 + 1
            · intro hjx
              have hle := get?_mono hTriee (by omega : j ≤ lo + (hi - lo) / 2)
                hjx (by rw [hmidval])
              omega
            · exact hspec.2 hcon j (by omega) hj2
        · by_cases hgtv : v > x
          · have hspec := ih (lo + (hi - lo) / 2 - lo) (by omega) xs lo
              (lo + (hi - lo) / 2) x rfl hTriee (by omega)
            simp only [ite_eq_right (by omega : ¬v < x), ite_eq_left hgtv] at *
            constructor
            · intro hcon
              obtain ⟨hk1, hk2, hk3, hk4⟩ := hspec.1 hcon
              exact ⟨hk1, by omega, hk3, hk4⟩
            · intro hcon j hj1 hj2
              by_cases hjmid : j < lo + (hi - lo) / 2
              · exact hspec.2 hcon j hj1 hjmid
              · intro hjx
                have hle := get?_mono hTriee (by omega : lo + (hi - lo) / 2 ≤ j)
                  (by rw [hmidval]) hjx
                omega
          · have hvx : v = x := by omega
            have hspec := ih (lo + (hi - lo) / 2 - lo) (by omega) xs lo
              (lo + (hi - lo) / 2) x rfl hTriee (by omega)
            simp only [ite_eq_right (by omega : ¬v < x), ite_eq_right (by omega : ¬v > x)] at *
            cases hrec : rechercheAux xs lo (lo + (hi - lo) / 2) x with
            | some k =>
              constructor
              · intro hcon
                rw [Option.some.injEq] at hcon
                subst hcon
                obtain ⟨hk1, hk2, hk3, hk4⟩ := hspec.1 hrec
                exact ⟨hk1, by omega, hk3, hk4⟩
              · intro hcon; simp at hcon
            | none =>
              constructor
              · intro hcon
                rw [Option.some.injEq] at hcon
                subst hcon
                refine ⟨hmid.1, hmid.2, ?_, ?_⟩
                · rw [hvx] at hmidval; exact hmidval
                · intro j hj1 hj2
                  exact hspec.2 hrec j hj1 hj2
              · intro hcon; simp at hcon
    · have hge : lo ≥ hi := by omega
      constructor
      · intro hcon
        have hdef : rechercheAux xs lo hi x = none := by
          unfold rechercheAux
          rw [ite_eq_left hge]
        rw [hdef] at hcon
        cases hcon
      · intro _ j hj1 hj2; omega

/-- Recherche dans la liste entière. -/
def recherche (xs : List Int) (x : Int) : Option Nat :=
  rechercheAux xs 0 xs.length x

theorem recherche_spec (xs : List Int) (x : Int) (hTriee : Triee xs) :
    (recherche xs x = some k →
      k < xs.length ∧ xs[k]? = some x ∧
        ∀ j, j < k → xs[j]? ≠ some x) ∧
    (recherche xs x = none →
      ∀ j, j < xs.length → xs[j]? ≠ some x) := by
  unfold recherche
  constructor
  · intro hk
    obtain ⟨hk1, hk2, hk3, hk4⟩ :=
      (@rechercheAux_spec _ xs.length xs 0 xs.length x (by simp) hTriee (by omega)).1 hk
    exact ⟨hk2, hk3, fun j hj => hk4 j (by omega) hj⟩
  · intro hn j hj
    have h2 := @rechercheAux_spec (k := 0) xs.length xs 0 xs.length x (by simp) hTriee (by omega)
    exact h2.2 hn j (by omega) hj

#print axioms rechercheAux_spec
#print axioms recherche_spec
