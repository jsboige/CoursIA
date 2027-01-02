/-
  CooperativeGames.LoiV — la première phrase de la loi V (EPIC #12204, tranche A19)
  =================================================================================

  Énoncé (A18, §6) : tous les ordres d'entrée donnent les mêmes gains si et
  seulement si le jeu est additif. Ici « le gain d'un joueur dans un ordre »
  est sa contribution marginale à l'ensemble de ses prédécesseurs ; quand on
  parcourt tous les ordres, cet ensemble de prédécesseurs parcourt tous les
  sous-ensembles ne contenant pas le joueur. L'équivalence est donc prouvée
  au niveau des coalitions (lemme d'échange, puis induction sur la coalition
  de prédécesseurs), et reportée aux ordres par `orderGain_eq_singleton`.
  La réciproque aux ordres est prouvée ici aussi (G11) : l'invariance des
  gains sur toutes les listes sans doublon contenant tous les joueurs
  annule les différences secondes, par échange de deux entrées
  consécutives (`secondDiff_zero_of_orderGain_invariant`).

  Ce qui est prouvé ici :
  - le lemme d'échange : échanger deux entrées consécutives change le gain
    de chacune des deux de la différence seconde, et ne change pas la
    coalition de prédécesseurs des autres joueurs (leur gain marginal est
    une fonction de cette seule coalition) ;
  - l'équivalence : toutes les différences secondes nulles si et seulement
    si le jeu est additif (poids `w i = v {i}`) ;
  - G11 : l'invariance des gains sur tous les ordres complets (listes sans
    doublon contenant tous les joueurs) est équivalente à l'additivité
    (`additive_iff_orderGain_invariant`) ;
  - un contre-exemple qui compile : `v {0} = v {1} = 1`, `v {0,1} = 3` —
    l'ordre compte (le gain marginal de 0 vaut 2 s'il entre après 1,
    1 s'il entre premier — les valeurs suivent de la définition ; le
    théorème énonce la différence, `≠`).

  Docstrings en français (règle lean-i18n) ; le jumeau `_en` est
  byte-identique hors commentaires.
-/

import CooperativeGames.Basic

open TUGame

namespace LoiV

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Différence seconde du jeu `G` en `i`, `j` à partir de la coalition `S` :
    ce que l'entrée de `j` avant `i` ajoute au gain marginal de `i` (et
    symétriquement). -/
def secondDiff (G : TUGame N) (i j : N) (S : Finset N) : ℝ :=
  G.v (insert i (insert j S)) - G.v (insert i S) - G.v (insert j S) + G.v S

/-- Un jeu est additif s'il est somme de poids de joueurs :
    `v S = ∑ i ∈ S, w i` pour un poids `w`. La convention `v ∅ = 0` est
    alors automatique (somme vide). -/
def Additive (G : TUGame N) : Prop :=
  ∃ w : N → ℝ, ∀ S : Finset N, G.v S = ∑ i ∈ S, w i

theorem union_singleton_eq_insert (S : Finset N) (i : N) :
    S ∪ {i} = insert i S := by
  ext x
  simp

theorem marginalContribution_eq_insert (G : TUGame N) (i : N) (S : Finset N) :
    G.marginalContribution i S = G.v (insert i S) - G.v S := by
  unfold TUGame.marginalContribution
  rw [union_singleton_eq_insert]

theorem secondDiff_comm (G : TUGame N) (i j : N) (S : Finset N) :
    secondDiff G i j S = secondDiff G j i S := by
  unfold secondDiff
  rw [Finset.insert_comm i j S]
  ring

/-- Lemme d'échange (premier joueur) : si `j` entre avant `i`, le gain
    marginal de `i` augmente de la différence seconde. -/
theorem exchange_i (G : TUGame N) {i j : N} {S : Finset N}
    (hji : j ≠ i) (hi : i ∉ S) (hj : j ∉ S) :
    G.marginalContribution i (insert j S) - G.marginalContribution i S
      = secondDiff G i j S := by
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold secondDiff
  ring

/-- Lemme d'échange (second joueur) : symétrique, la différence seconde
    vaut la même pour `j`. -/
theorem exchange_j (G : TUGame N) {i j : N} {S : Finset N}
    (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    G.marginalContribution j (insert i S) - G.marginalContribution j S
      = secondDiff G j i S := by
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold secondDiff
  ring

/-- Si toutes les différences secondes s'annulent, le gain marginal d'un
    joueur ne dépend pas de la coalition de prédécesseurs : il vaut
    `v {i}`. C'est le contenu « tous les ordres donnent les mêmes gains ». -/
theorem marginal_eq_singleton_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0)
    (i : N) (S : Finset N) (hi : i ∉ S) :
    G.marginalContribution i S = G.v {i} := by
  revert hi
  induction S using Finset.induction_on generalizing i with
  | empty =>
      intro _
      rw [marginalContribution_eq_insert]
      simp [G.empty_zero]
  | @insert a S ha ih =>
      intro hi_insert
      have hiS : i ∉ S := fun hmem => hi_insert (Finset.mem_insert_of_mem hmem)
      have hai : a ≠ i := fun h => hi_insert (by simp [h])
      have hdiff := h i a S hai.symm hiS ha
      have hexch := exchange_i G (j := a) (S := S) hai hiS ha
      have hstep : G.marginalContribution i (insert a S) = G.marginalContribution i S := by
        have := hexch
        rw [hdiff] at this
        linarith
      rw [hstep, ih i hiS]

/-- Un jeu additif a toutes ses différences secondes nulles. -/
theorem secondDiff_zero_of_additive (G : TUGame N) (hG : Additive G)
    {i j : N} {S : Finset N} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    secondDiff G i j S = 0 := by
  obtain ⟨w, hw⟩ := hG
  unfold secondDiff
  rw [hw, hw, hw, hw]
  have h1 : ∑ x ∈ insert i (insert j S), w x = w i + w j + ∑ x ∈ S, w x := by
    rw [Finset.sum_insert (by simp [hi, hj, hij]), Finset.sum_insert hj]
    ring
  have h2 : ∑ x ∈ insert i S, w x = w i + ∑ x ∈ S, w x := Finset.sum_insert hi
  have h3 : ∑ x ∈ insert j S, w x = w j + ∑ x ∈ S, w x := Finset.sum_insert hj
  rw [h1, h2, h3]
  ring

/-- Si toutes les différences secondes s'annulent, le jeu est additif,
    de poids `w i = v {i}`. -/
theorem additive_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) :
    Additive G := by
  refine ⟨fun i => G.v {i}, ?_⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp [G.empty_zero]
  | @insert a S ha ih =>
      have hstep : G.v (insert a S) = G.v {a} + G.v S := by
        have hm := marginal_eq_singleton_of_secondDiff_zero G h a S ha
        rw [marginalContribution_eq_insert] at hm
        linarith
      rw [hstep, ih, Finset.sum_insert ha]

/-- Première phrase de la loi V : toutes les différences secondes nulles
    si et seulement si le jeu est additif. -/
theorem secondDiff_zero_iff_additive (G : TUGame N) :
    (∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) ↔ Additive G :=
  ⟨additive_of_secondDiff_zero G, fun hG i j S hij hi hj =>
    secondDiff_zero_of_additive G hG hij hi hj⟩

/-- Les prédécesseurs de `i` dans l'ordre `π` : les éléments qui précèdent
    la première occurrence de `i`. -/
def predecessors (π : List N) (i : N) : Finset N :=
  (π.takeWhile (· ≠ i)).toFinset

theorem not_mem_predecessors (π : List N) (i : N) :
    i ∉ predecessors π i := by
  intro hmem
  rw [predecessors, List.mem_toFinset] at hmem
  simpa using List.mem_takeWhile_imp hmem

/-- Le gain de `i` dans l'ordre `π` : sa contribution marginale aux
    prédécesseurs. -/
def orderGain (G : TUGame N) (π : List N) (i : N) : ℝ :=
  G.marginalContribution i (predecessors π i)

/-- Conséquence aux ordres : si toutes les différences secondes
    s'annulent, le gain de `i` vaut `v {i}` dans *chaque* ordre. -/
theorem orderGain_eq_singleton_of_secondDiff_zero (G : TUGame N)
    (h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0) (π : List N) (i : N) :
    orderGain G π i = G.v {i} :=
  marginal_eq_singleton_of_secondDiff_zero G h i _ (not_mem_predecessors π i)

/-- `takeWhile (· ≠ i)` sur `l ++ i :: rest` rend `l` dès que tous les
    éléments de `l` diffèrent de `i`. -/
lemma takeWhile_append_cons_of_forall_ne (l : List N) (i : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ i) : (l ++ i :: rest).takeWhile (· ≠ i) = l := by
  induction l with
  | nil => simp [List.takeWhile]
  | cons a l ih =>
      have ha : a ≠ i := h a (by simp)
      have hl : ∀ x ∈ l, x ≠ i := fun x hx => h x (by simp [hx])
      rw [List.cons_append, List.takeWhile_cons, ih hl]
      simp [ha]

/-- Deux têtes consécutives : `takeWhile (· ≠ j)` sur `l ++ i :: j :: rest`
    rend `l ++ [i]` dès que tous les éléments de `l` diffèrent de `j` et
    `i ≠ j`. -/
lemma takeWhile_append_cons_cons_of_forall_ne (l : List N) (i j : N)
    (rest : List N) (h : ∀ x ∈ l, x ≠ j) (hij : i ≠ j) :
    (l ++ i :: j :: rest).takeWhile (· ≠ j) = l ++ [i] := by
  induction l with
  | nil => simp [List.takeWhile, hij]
  | cons a l ih =>
      have ha : a ≠ j := h a (by simp)
      have hl : ∀ x ∈ l, x ≠ j := fun x hx => h x (by simp [hx])
      rw [List.cons_append, List.takeWhile_cons, ih hl]
      simp [ha]

/-- Les prédécesseurs de `i` dans `l ++ i :: rest` sont exactement `l`. -/
lemma predecessors_append_cons (l : List N) (i : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ i) : predecessors (l ++ i :: rest) i = l.toFinset := by
  unfold predecessors
  rw [takeWhile_append_cons_of_forall_ne l i rest h]

/-- Les prédécesseurs de `j` dans `l ++ i :: j :: rest` sont `l ++ [i]`. -/
lemma predecessors_append_cons_cons (l : List N) (i j : N) (rest : List N)
    (h : ∀ x ∈ l, x ≠ j) (hij : i ≠ j) :
    predecessors (l ++ i :: j :: rest) j = (l ++ [i]).toFinset := by
  unfold predecessors
  rw [takeWhile_append_cons_cons_of_forall_ne l i j rest h hij]

/-- Sans doublon : `l ++ a :: b :: m` quand les quatre blocs sont deux à
    deux disjoints au sens élémentaire et `l`, `m` sont sans doublon. -/
lemma nodup_append_two {l m : List N} {a b : N}
    (hl : l.Nodup) (hm : m.Nodup)
    (ha_l : ∀ x ∈ l, x ≠ a) (hb_l : ∀ x ∈ l, x ≠ b)
    (ha_m : ∀ x ∈ m, x ≠ a) (hb_m : ∀ x ∈ m, x ≠ b)
    (hlm : ∀ x ∈ l, ∀ y ∈ m, x ≠ y) (hab : a ≠ b) :
    (l ++ a :: b :: m).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hab, fun h => ha_m a h rfl⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => hb_m b h rfl, hm⟩
  · intro x hx y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact ha_l x hx
    · exact hb_l x hx
    · exact hlm x hx y hy

/-- Tout élément de `l`, `a`, `b` ou `m` appartient à `l ++ a :: b :: m`. -/
lemma mem_append_two {l m : List N} {a b : N} {x : N}
    (h : x ∈ l ∨ x = a ∨ x = b ∨ x ∈ m) : x ∈ l ++ a :: b :: m := by
  rcases h with h | rfl | rfl | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (by simp)
  · exact List.mem_append_right _ (by simp)
  · exact List.mem_append_right _ (by simp [h])

/-- La liste restant après `S`, `i` et `j` : les joueurs hors de
    `insert j (insert i S)`. -/
def restAfter (S : Finset N) (i j : N) : Finset N :=
  Finset.univ \ insert j (insert i S)

lemma not_mem_restAfter_S {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ∉ S := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.2.2

lemma not_mem_restAfter_i {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ≠ i := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.2.1

lemma not_mem_restAfter_j {S : Finset N} {i j : N} {x : N}
    (hx : x ∈ restAfter S i j) : x ≠ j := by
  have h := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_insert, not_or] at h
  exact h.1

lemma mem_restAfter_of_not_mem {S : Finset N} {i j : N} {x : N}
    (hxS : x ∉ S) (hxi : x ≠ i) (hxj : x ≠ j) : x ∈ restAfter S i j := by
  rw [restAfter, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ x, ?_⟩
  simp only [Finset.mem_insert, not_or]
  exact ⟨hxj, hxi, hxS⟩

/-- Les deux ordres `S.toList ++ i :: j :: R.toList` et
    `S.toList ++ j :: i :: R.toList` sont sans doublon et contiennent
    tous les joueurs, quand `i ≠ j`, `i ∉ S`, `j ∉ S`. -/
lemma orders_valid (S : Finset N) {i j : N} (hij : i ≠ j) (hi : i ∉ S)
    (hj : j ∉ S) :
    (S.toList ++ i :: j :: (restAfter S i j).toList).Nodup ∧
    (S.toList ++ j :: i :: (restAfter S i j).toList).Nodup ∧
    (∀ x, x ∈ S.toList ++ i :: j :: (restAfter S i j).toList) ∧
    (∀ x, x ∈ S.toList ++ j :: i :: (restAfter S i j).toList) := by
  have hS_not_i : ∀ x ∈ S.toList, x ≠ i := by
    intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
  have hS_not_j : ∀ x ∈ S.toList, x ≠ j := by
    intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hj (h ▸ hx)
  have hR_not_i : ∀ x ∈ (restAfter S i j).toList, x ≠ i := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_i hx
  have hR_not_j : ∀ x ∈ (restAfter S i j).toList, x ≠ j := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_j hx
  have hR_not_S : ∀ x ∈ (restAfter S i j).toList, x ∉ S := by
    intro x hx; rw [Finset.mem_toList] at hx; exact not_mem_restAfter_S hx
  have hS_R : ∀ x ∈ S.toList, ∀ y ∈ (restAfter S i j).toList, x ≠ y := by
    intro x hx y hy hxy
    rw [Finset.mem_toList] at hx
    exact hR_not_S y hy (hxy ▸ hx)
  have hcover : ∀ x : N, x ∈ S ∨ x = i ∨ x = j ∨ x ∈ restAfter S i j := by
    intro x
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · by_cases hxi : x = i
      · exact Or.inr (Or.inl hxi)
      · by_cases hxj : x = j
        · exact Or.inr (Or.inr (Or.inl hxj))
        · exact Or.inr (Or.inr (Or.inr (mem_restAfter_of_not_mem hxS hxi hxj)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nodup_append_two (Finset.nodup_toList S) (Finset.nodup_toList _)
      hS_not_i hS_not_j hR_not_i hR_not_j hS_R hij
  · exact nodup_append_two (Finset.nodup_toList S) (Finset.nodup_toList _)
      hS_not_j hS_not_i hR_not_j hR_not_i hS_R hij.symm
  · intro x
    apply mem_append_two
    rcases hcover x with h | rfl | rfl | h
    · exact Or.inl (Finset.mem_toList.mpr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mpr h)))
  · intro x
    apply mem_append_two
    rcases hcover x with h | rfl | rfl | h
    · exact Or.inl (Finset.mem_toList.mpr h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_toList.mpr h)))

/-- G11 (sens direct aux ordres) : si les gains sont invariants pour
    toutes les listes sans doublon contenant tous les joueurs, alors
    toutes les différences secondes s'annulent : les deux ordres ne
    différant que par l'échange consécutif de `i` et `j` donnent le
    même gain marginal à `i`, et `exchange_i` identifie la différence
    au gain marginal à `insert j S` moins celui à `S`. -/
theorem secondDiff_zero_of_orderGain_invariant (G : TUGame N)
    (h : ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i)
    {i j : N} {S : Finset N} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) :
    secondDiff G i j S = 0 := by
  obtain ⟨hnd1, hnd2, hcov1, hcov2⟩ := orders_valid S hij hi hj
  have hinv := h (S.toList ++ i :: j :: (restAfter S i j).toList)
    (S.toList ++ j :: i :: (restAfter S i j).toList) hnd1 hnd2 hcov1 hcov2 i
  have hpred1 : predecessors (S.toList ++ i :: j :: (restAfter S i j).toList) i = S := by
    have hnot : ∀ x ∈ S.toList, x ≠ i := by
      intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
    rw [predecessors_append_cons S.toList i (j :: (restAfter S i j).toList) hnot,
      Finset.toList_toFinset]
  have hpred2 : predecessors (S.toList ++ j :: i :: (restAfter S i j).toList) i =
      insert j S := by
    have hnot : ∀ x ∈ S.toList, x ≠ i := by
      intro x hx; rw [Finset.mem_toList] at hx; exact fun h => hi (h ▸ hx)
    rw [predecessors_append_cons_cons S.toList j i (restAfter S i j).toList hnot hij.symm]
    simp [List.toFinset_append, Finset.toList_toFinset]
  unfold orderGain at hinv
  rw [hpred1, hpred2] at hinv
  have hexch := exchange_i G (j := j) (S := S) hij.symm hi hj
  rw [hinv] at hexch
  simp only [sub_self] at hexch
  exact hexch.symm

/-- G11 : l'invariance des gains sur tous les ordres complets (listes
    sans doublon contenant tous les joueurs) implique l'additivité. -/
theorem additive_of_orderGain_invariant (G : TUGame N)
    (h : ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i) :
    Additive G :=
  (secondDiff_zero_iff_additive G).mp
    (fun i j S hij hi hj => secondDiff_zero_of_orderGain_invariant G h hij hi hj)

/-- G11 (réciproque, déjà contenue dans `LoiV`) : un jeu additif a des
    gains invariants, car chaque gain vaut `v {i}` dans tout ordre. -/
theorem orderGain_invariant_of_additive (G : TUGame N) (hG : Additive G) :
    ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
      ∀ i, orderGain G π₁ i = orderGain G π₂ i := by
  intro π₁ π₂ _ _ _ _ i
  have h : ∀ (i j : N) (S : Finset N), i ≠ j → i ∉ S → j ∉ S →
      secondDiff G i j S = 0 :=
    fun i j S hij hi hj => secondDiff_zero_of_additive G hG hij hi hj
  rw [orderGain_eq_singleton_of_secondDiff_zero G h π₁ i,
    orderGain_eq_singleton_of_secondDiff_zero G h π₂ i]

/-- G11 : équivalence complète — gains invariants sur les ordres
    complets si et seulement si le jeu est additif. -/
theorem additive_iff_orderGain_invariant (G : TUGame N) :
    Additive G ↔
      ∀ π₁ π₂ : List N, π₁.Nodup → π₂.Nodup → (∀ i, i ∈ π₁) → (∀ i, i ∈ π₂) →
        ∀ i, orderGain G π₁ i = orderGain G π₂ i :=
  ⟨orderGain_invariant_of_additive G, fun h => additive_of_orderGain_invariant G h⟩

/-- Contre-exemple qui compile : deux joueurs, `v {0} = v {1} = 1` et
    `v {0,1} = 3`. L'ordre compte — le gain marginal de 0 vaut 2 s'il
    entre après 1, 1 s'il entre premier ; le théorème énonce la
    différence (`≠`). -/
def synergyGame : TUGame (Fin 2) where
  v := fun S => (S.card : ℝ) + if S = Finset.univ then 1 else 0
  empty_zero := by
    have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [Finset.card_empty, hne]

theorem synergy_secondDiff_ne_zero :
    secondDiff synergyGame 0 1 ∅ ≠ 0 := by
  have h_univ : insert (0 : Fin 2) (insert (1 : Fin 2) (∅ : Finset (Fin 2))) = Finset.univ := by decide
  have h01 : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by decide
  have h10 : insert (1 : Fin 2) (∅ : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by decide
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h01u : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  unfold secondDiff synergyGame
  simp [h_univ, h01, h10, hne, h01u]
  norm_num

theorem synergy_marginal_differs :
    synergyGame.marginalContribution (0 : Fin 2) ({1} : Finset (Fin 2)) ≠
    synergyGame.marginalContribution (0 : Fin 2) ∅ := by
  have h01 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  rw [marginalContribution_eq_insert, marginalContribution_eq_insert]
  unfold synergyGame
  simp [h01, hne]

theorem synergy_not_additive : ¬ Additive synergyGame := by
  intro hG
  exact synergy_secondDiff_ne_zero
    (secondDiff_zero_of_additive synergyGame hG (by decide) (by simp) (by simp))

end LoiV
