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
  La réciproque aux ordres (indépendance des gains ⇒ annulation des
  différences secondes) n'est pas prouvée ici ; elle suit du lemme
  d'échange.

  Ce qui est prouvé ici :
  - le lemme d'échange : échanger deux entrées consécutives change le gain
    de chacune des deux de la différence seconde, et ne change pas la
    coalition de prédécesseurs des autres joueurs (leur gain marginal est
    une fonction de cette seule coalition) ;
  - l'équivalence : toutes les différences secondes nulles si et seulement
    si le jeu est additif (poids `w i = v {i}`) ;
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
