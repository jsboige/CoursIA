import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles

/-!
# Sudoku.Rectangles — le rectangle d'unicité

Tranche T5h de #31021, issue fille #31896 — premier pas : `unique_rectangle` type 1
(le type canonique) ; les types 2-6, `hidden_rectangle` et `avoidable_rectangle`
(qui exige l'unicité de l'état **initial**, pas de l'état courant) suivent dans le
même module.

Trois coins libres n'ont que deux candidats communs. Si le quatrième prenait
l'une de ces valeurs, l'échange sur les quatre coins donnerait une seconde
solution compatible. Le motif traverse exactement deux blocs : chaque maison
touchée contient une arête, pas un coin isolé. Le témoin à deux solutions montre
pourquoi l'hypothèse `State.HasUniqueSolution` est nécessaire.
-/

namespace Sudoku

variable {ι V : Type*}

/-- Les quatre coins, dans l'ordre `A, B, C, D`, avec `A, B` dans la première colonne. -/
def rectangleCorners [DecidableEq ι] (corner : Fin 4 → ι) : Finset ι :=
  {corner 0, corner 1, corner 2, corner 3}

/-- L'arête horizontale de la ligne `i`. -/
def rectangleRowEdge [DecidableEq ι] (corner : Fin 4 → ι) (i : Fin 2) : Finset ι :=
  if i = 0 then {corner 0, corner 2} else {corner 1, corner 3}

/-- L'arête verticale de la colonne `i`. -/
def rectangleColEdge [DecidableEq ι] (corner : Fin 4 → ι) (i : Fin 2) : Finset ι :=
  if i = 0 then {corner 0, corner 1} else {corner 2, corner 3}

/-- La géométrie à deux blocs, exprimée par les intersections avec les portées.
    Les portées abstraites ne portent pas d'étiquette ligne, colonne ou bloc : on
    nomme ici les six maisons et on vérifie aussi toute autre portée. -/
structure RectangleGeometry [DecidableEq ι] (scopes : Scopes ι) where
  /-- Les quatre coins ordonnés. -/
  corner : Fin 4 → ι
  /-- Les quatre coins sont distincts. -/
  corner_inj : Function.Injective corner
  /-- Les deux lignes. -/
  rows : Fin 2 → Finset ι
  /-- Les deux colonnes. -/
  cols : Fin 2 → Finset ι
  /-- Les deux blocs qui rencontrent le rectangle. -/
  blocks : Fin 2 → Finset ι
  /-- Les six maisons sont des portées de la grille. -/
  houses_mem : ∀ i, rows i ∈ scopes ∧ cols i ∈ scopes ∧ blocks i ∈ scopes
  /-- Une ligne rencontre le rectangle sur son arête horizontale. -/
  row_cut : ∀ i, rows i ∩ rectangleCorners corner = rectangleRowEdge corner i
  /-- Une colonne rencontre le rectangle sur son arête verticale. -/
  col_cut : ∀ i, cols i ∩ rectangleCorners corner = rectangleColEdge corner i
  /-- Les blocs découpent les quatre coins selon les lignes ou selon les colonnes. -/
  block_cut : (∀ i, blocks i ∩ rectangleCorners corner = rectangleRowEdge corner i) ∨
    (∀ i, blocks i ∩ rectangleCorners corner = rectangleColEdge corner i)
  /-- Aucune portée ne coupe un coin isolé, une diagonale ou les quatre coins. -/
  scope_cut : ∀ s ∈ scopes, s ∩ rectangleCorners corner = ∅ ∨
    (∃ i, s ∩ rectangleCorners corner = rectangleRowEdge corner i) ∨
    (∃ i, s ∩ rectangleCorners corner = rectangleColEdge corner i)

/-- La prémisse du rectangle d'unicité de type 1 : trois coins serrés et un
    quatrième coin libre, cible de l'élimination des deux valeurs partagées. -/
structure UniqueRectangle [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La première valeur partagée. -/
  a : V
  /-- La seconde valeur partagée. -/
  b : V
  /-- Les deux valeurs sont distinctes. -/
  values_ne : a ≠ b
  /-- Aucun coin ne porte de valeur fixée. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- Les trois coins autres que `D` n'ont que les deux valeurs partagées. -/
  tight : ∀ i : Fin 4, i ≠ 3 → ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b
  /-- Le coin `D` porte les deux candidats à éliminer. -/
  target_cands : State.Candidate scopes st (geometry.corner 3) a ∧
    State.Candidate scopes st (geometry.corner 3) b

/-- Dans une portée touchée, chaque coin a un autre coin pour partenaire. -/
theorem RectangleGeometry.partner [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) {s : Finset ι} (hs : s ∈ scopes)
    {x : ι} (hx : x ∈ s) (hxc : x ∈ rectangleCorners G.corner) :
    ∃ z ∈ s, z ∈ rectangleCorners G.corner ∧ x ≠ z := by
  have hxcut := Finset.mem_inter.mpr ⟨hx, hxc⟩
  have fromEdge (i j : Fin 4) (hij : i ≠ j)
      (he : s ∩ rectangleCorners G.corner = {G.corner i, G.corner j}) :
      ∃ z ∈ s, z ∈ rectangleCorners G.corner ∧ x ≠ z := by
    have hne : G.corner i ≠ G.corner j := fun h => hij (G.corner_inj h)
    have hp : G.corner i ∈ s ∩ rectangleCorners G.corner := by rw [he]; simp
    have hq : G.corner j ∈ s ∩ rectangleCorners G.corner := by rw [he]; simp
    have hmem : x = G.corner i ∨ x = G.corner j := by simpa [he] using hxcut
    rcases hmem with h | h
    · exact ⟨G.corner j, (Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp hq).2,
        fun e => hne (h.symm.trans e)⟩
    · exact ⟨G.corner i, (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2,
        fun e => hne.symm (h.symm.trans e)⟩
  rcases G.scope_cut s hs with he | ⟨i, he⟩ | ⟨i, he⟩
  · rw [he] at hxcut
    simp at hxcut
  · by_cases hi : i = 0
    · exact fromEdge 0 2 (by decide) (by simpa [rectangleRowEdge, hi] using he)
    · exact fromEdge 1 3 (by decide) (by simpa [rectangleRowEdge, hi] using he)
  · by_cases hi : i = 0
    · exact fromEdge 0 1 (by decide) (by simpa [rectangleColEdge, hi] using he)
    · exact fromEdge 2 3 (by decide) (by simpa [rectangleColEdge, hi] using he)

/-- La transposition des deux valeurs, identique ailleurs. -/
private def rectangleSwap [DecidableEq V] (a b v : V) : V :=
  if v = a then b else if v = b then a else v

/-- Deux transpositions successives rendent la valeur initiale. -/
private theorem rectangleSwap_involutive [DecidableEq V] {a b : V} (hab : a ≠ b) (v : V) :
    rectangleSwap a b (rectangleSwap a b v) = v := by
  by_cases ha : v = a
  · simp [rectangleSwap, ha, hab.symm]
  · by_cases hb : v = b <;> simp [rectangleSwap, ha, hb, hab.symm]

/-- Le motif complet est mortel : inverser les deux valeurs sur les quatre coins
    donne une solution compatible distincte. Hors des coins, rien ne change. -/
theorem UniqueRectangle.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b) :
    ∃ τ, State.Compatible scopes st τ ∧ τ ≠ σ := by
  let corners := rectangleCorners R.geometry.corner
  let τ : Solution ι V := fun x =>
    if x ∈ corners then rectangleSwap R.a R.b (σ x) else σ x
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro s hs x y hx hy heq
    have had := hσ.1 s hs
    -- Une valeur échangée était déjà portée par le partenaire dans la même maison.
    have mixed (p q : ι) (hp : p ∈ s) (hq : q ∈ s)
        (hpc : p ∈ corners) (hqc : q ∉ corners) (h : τ p = τ q) : False := by
      obtain ⟨z, hzs, hzc, hpz⟩ := R.geometry.partner hs hp hpc
      have hd : σ p ≠ σ z := fun e => hpz (had hp hzs e)
      have hswap : rectangleSwap R.a R.b (σ p) = σ z := by
        rcases hvals p hpc with hpa | hpb <;> rcases hvals z hzc with hza | hzb
        · exact (hd (hpa.trans hza.symm)).elim
        · simp [rectangleSwap, hpa, hzb]
        · simp [rectangleSwap, hpb, hza, R.values_ne.symm]
        · exact (hd (hpb.trans hzb.symm)).elim
      have hzq : σ z = σ q := by
        simpa only [τ, if_pos hpc, if_neg hqc, hswap] using h
      exact hqc ((had hzs hq hzq) ▸ hzc)
    by_cases hxc : x ∈ corners <;> by_cases hyc : y ∈ corners
    · apply had hx hy
      have h : rectangleSwap R.a R.b (σ x) = rectangleSwap R.a R.b (σ y) := by
        simpa only [τ, if_pos hxc, if_pos hyc] using heq
      simpa only [rectangleSwap_involutive R.values_ne] using
        congrArg (rectangleSwap R.a R.b) h
    · exact (mixed x y hx hy hxc hyc heq).elim
    · exact (mixed y x hy hx hyc hxc heq.symm).elim
    · exact had hx hy (by simpa only [τ, if_neg hxc, if_neg hyc] using heq)
  · intro x v hv
    by_cases hx : x ∈ corners
    · rw [R.free x hx] at hv
      cases hv
    · simpa only [τ, if_neg hx] using hσ.2 x v hv
  · intro heq
    have hmem : R.geometry.corner 3 ∈ corners := by simp [corners, rectangleCorners]
    have h := congrArg (fun f : Solution ι V => f (R.geometry.corner 3)) heq
    change τ (R.geometry.corner 3) = σ (R.geometry.corner 3) at h
    rcases hvals _ hmem with hv | hv
    · apply R.values_ne.symm
      simpa [τ, hmem, hv, rectangleSwap] using h
    · apply R.values_ne
      simpa [τ, hmem, hv, rectangleSwap, R.values_ne.symm] using h

/-- **Type 1.** Sous l'hypothèse d'unicité, le quatrième coin ne prend aucune des
    deux valeurs partagées. Appliquer le théorème une fois par valeur. -/
theorem unique_rectangle_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.a ∨ v = R.b) (htarget : c' = R.geometry.corner 3) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  subst c'
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have htight (i : Fin 4) (hi : i ≠ 3) : σ (R.geometry.corner i) = R.a ∨
      σ (R.geometry.corner i) = R.b := by
    have hm : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
      fin_cases i <;> simp [rectangleCorners]
    exact (R.tight i hi _).mp (State.candidate_of_compatible hstate (R.free _ hm))
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact htight 0 (by decide)
    · exact htight 1 (by decide)
    · exact htight 2 (by decide)
    · rw [hval]
      exact hv
  obtain ⟨τ, hτ, hne⟩ := R.exists_swapped σ hstate hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ hstate).symm)

/-- Une élimination du type 1 préserve exactement les solutions compatibles. -/
theorem unique_rectangle_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.a ∨ v = R.b) (htarget : c' = R.geometry.corner 3) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_elim_justified R hUniq c' v hv htarget)

/-! ## Témoins

Les coins `0, 1, 2, 3` ont pour partenaire extérieur la cellule `5` sur le second
bloc. Cette cellule voit les indices `6` et `7`, mais la cible `3` ne les voit pas.
L'indice `4 = 2` serre les trois premiers coins sans toucher la cible. Changer
l'indice `7` de `2` à `0` conserve le motif de candidats mais permet les deux
solutions échangées.
-/

/-- Deux lignes, deux colonnes, deux blocs et deux portées auxiliaires. -/
def rectangleExampleScopes : Scopes (Fin 8) :=
  {({0, 2, 4} : Finset (Fin 8)), {1, 3}, {0, 1}, {2, 3}, {0, 1, 4}, {2, 3, 5}, {5, 6}, {5, 7}}

/-- Les indices du modèle, avec une valeur paramétrable en `7`. -/
def rectangleExampleState (clue : Fin 3) : State (Fin 8) (Fin 3) :=
  fun x => if x = 4 then some 2 else if x = 6 then some 1 else if x = 7 then some clue else none

/-- Les quatre coins sont numérotés de `0` à `3`. -/
private def rectangleExampleCorner (i : Fin 4) : Fin 8 := ⟨i.val, by omega⟩

/-- Les blocs du modèle suivent les colonnes du rectangle. -/
def rectangleExampleGeometry : RectangleGeometry rectangleExampleScopes where
  corner := rectangleExampleCorner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 8 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3}
  cols := fun i => if i = 0 then {0, 1} else {2, 3}
  blocks := fun i => if i = 0 then {0, 1, 4} else {2, 3, 5}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inr (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleExampleScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des paires par recherche dans le type fini des portées du modèle. -/
local instance rectangleExamplePeerDecidable (x y : Fin 8) :
    Decidable (IsPeer rectangleExampleScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleExampleScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des huit cellules du modèle. -/
local instance rectangleExampleCandidateDecidable (clue : Fin 3) (x : Fin 8) (v : Fin 3) :
    Decidable (State.Candidate rectangleExampleScopes (rectangleExampleState clue) x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance rectangleExampleCompatibleDecidable (clue : Fin 3) (σ : Solution (Fin 8) (Fin 3)) :
    Decidable (State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleExampleScopes, ∀ x y : Fin 8,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleExampleState clue x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les trois coins serrés et les deux candidats de la cible, pour tout indice `7`. -/
def rectangleExamplePremises (clue : Fin 3) :
    UniqueRectangle rectangleExampleScopes (rectangleExampleState clue) where
  geometry := rectangleExampleGeometry
  a := 0
  b := 1
  values_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleExampleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight := by
    intro i hi v
    fin_cases i <;> first
      | exact (hi rfl).elim
      | fin_cases clue <;> fin_cases v <;> decide
  target_cands := by fin_cases clue <;> decide

/-- Une affectation du modèle : les cellules `1` et `2` ont la même valeur. -/
private def rectangleExampleSolution (clue a b d y : Fin 3) : Solution (Fin 8) (Fin 3) :=
  fun x => if x = 0 then a else if x = 1 ∨ x = 2 then b else if x = 3 then d
    else if x = 4 then 2 else if x = 5 then y else if x = 6 then 1 else clue

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem rectangleExample_ne {clue : Fin 3} {σ : Solution (Fin 8) (Fin 3)}
    (hσ : State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ)
    {x y : Fin 8} (hpeer : IsPeer rectangleExampleScopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Les égalités et exclusions locales utilisées pour compter les solutions du modèle. -/
private theorem rectangleExample_constraints {clue : Fin 3} {σ : Solution (Fin 8) (Fin 3)}
    (hσ : State.Compatible rectangleExampleScopes (rectangleExampleState clue) σ) :
    σ 4 = 2 ∧ σ 6 = 1 ∧ σ 7 = clue ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧
    σ 2 ≠ σ 3 ∧ σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 ∧ σ 5 ≠ 1 ∧ σ 5 ≠ clue := by
  have h4 : σ 4 = 2 := hσ.2 4 2 rfl
  have h6 : σ 6 = 1 := hσ.2 6 1 rfl
  have h7 : σ 7 = clue := hσ.2 7 clue rfl
  refine ⟨h4, h6, h7, ?_, ?_, ?_, rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), rectangleExample_ne hσ (by decide),
    rectangleExample_ne hσ (by decide), ?_, ?_⟩
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h4]; exact rectangleExample_ne hσ (by decide)
  · rw [← h6]; exact rectangleExample_ne hσ (by decide)
  · rw [← h7]; exact rectangleExample_ne hσ (by decide)

/-- L'affectation unique du témoin : les coins portent `0, 1, 1, 2`. -/
def rectangleWitnessSolution : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 2 0 1 2 0

/-- Le témoin avec l'indice `7 = 2` admet exactement une solution compatible. -/
theorem rectangleWitness_unique :
    State.HasUniqueSolution rectangleExampleScopes (rectangleExampleState 2) := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleWitnessSolution, by decide, ?_⟩
  intro σ hσ
  obtain ⟨h4, h6, h7, _, _, h2, h01, h02, _, h23, h25, h35, h5a, h5b⟩ :=
    rectangleExample_constraints hσ
  have h5 : σ 5 = 0 :=
    (by decide : ∀ y : Fin 3, y ≠ 1 → y ≠ 2 → y = 0) _ h5a h5b
  have h25' : σ 2 ≠ 0 := h5 ▸ h25
  have h35' : σ 3 ≠ 0 := h5 ▸ h35
  have hc : σ 2 = 1 :=
    (by decide : ∀ c : Fin 3, c ≠ 2 → c ≠ 0 → c = 1) _ h2 h25'
  have hd : σ 3 = 2 :=
    (by decide : ∀ d : Fin 3, d ≠ 0 → (1 : Fin 3) ≠ d → d = 2) _ h35' (hc ▸ h23)
  have ha : σ 0 = 0 := by
    have h0 := (rectangleExample_constraints hσ).2.2.2.1
    exact (by decide : ∀ a : Fin 3, a ≠ 2 → a ≠ 1 → a = 0) _ h0 (hc ▸ h02)
  have hb : σ 1 = 1 := by
    have h1 := (rectangleExample_constraints hσ).2.2.2.2.1
    exact (by decide : ∀ b : Fin 3, b ≠ 2 → (0 : Fin 3) ≠ b → b = 1) _ h1 (ha ▸ h01)
  funext i
  fin_cases i <;> simp [rectangleWitnessSolution, rectangleExampleSolution, *]

/-- Le coin cible a exactement trois candidats avant l'étape. -/
theorem rectangleWitness_target (v : Fin 3) :
    State.Candidate rectangleExampleScopes (rectangleExampleState 2) 3 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- Le type 1 justifie chacune des deux éliminations sur le témoin. -/
theorem witness_unique_rectangle_fires (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes (rectangleExampleState 2))
      (Effect.elim 3 v) :=
  unique_rectangle_elim_justified (rectangleExamplePremises 2) rectangleWitness_unique 3 v hv rfl

/-- Chaque valeur visée est candidate avant l'étape et ne l'est plus après. -/
theorem witness_unique_rectangle_mords (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    (candidateBoard rectangleExampleScopes (rectangleExampleState 2)).cands 3 v ∧
    ¬ (Effect.apply (candidateBoard rectangleExampleScopes (rectangleExampleState 2))
      (Effect.elim 3 v)).cands 3 v := by
  refine ⟨Or.inr ((rectangleWitness_target v).mpr ?_), ?_⟩
  · rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp [Effect.apply_elim]

/-! ## Contre-exemple : omettre l'hypothèse d'unicité -/

/-- Le contre-exemple garde exactement le même motif : seul l'indice `7` change. -/
def twoSolutionRectangle : UniqueRectangle rectangleExampleScopes (rectangleExampleState 0) :=
  rectangleExamplePremises 0

/-- Première solution du contre-exemple : la cible vaut `0`. -/
def rectangleSolutionZero : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 0 0 1 0 2

/-- Seconde solution du contre-exemple : la cible vaut `1`. -/
def rectangleSolutionOne : Solution (Fin 8) (Fin 3) := rectangleExampleSolution 0 1 0 1 2

/-- Le contre-exemple admet ces deux solutions, distinctes, et aucune autre. -/
theorem rectangle_exactly_two_solutions :
    rectangleSolutionZero ≠ rectangleSolutionOne ∧
    ∀ σ, State.Compatible rectangleExampleScopes (rectangleExampleState 0) σ ↔
      σ = rectangleSolutionZero ∨ σ = rectangleSolutionOne := by
  refine ⟨?_, ?_⟩
  · intro h
    have he : (0 : Fin 3) = 1 := congrArg (fun σ : Solution (Fin 8) (Fin 3) => σ 3) h
    exact absurd he (by decide)
  · intro σ
    constructor
    · intro hσ
      obtain ⟨h4, h6, h7, h0, h1, h2, h01, h02, h13, _, _, h35, h5a, h5b⟩ :=
        rectangleExample_constraints hσ
      have h5 : σ 5 = 2 :=
        (by decide : ∀ y : Fin 3, y ≠ 1 → y ≠ 0 → y = 2) _ h5a h5b
      have h3 : σ 3 ≠ 2 := h5 ▸ h35
      have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
          (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
        (by decide : ∀ a b c d : Fin 3,
          a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
          (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
          _ _ _ _ h0 h1 h2 h3 h01 h02 h13
      rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · left
        funext i
        fin_cases i <;> simp [rectangleSolutionZero, rectangleExampleSolution, *]
      · right
        funext i
        fin_cases i <;> simp [rectangleSolutionOne, rectangleExampleSolution, *]
    · rintro (rfl | rfl) <;> decide

/-- Sans unicité, la solution qui porte la valeur visée réfute l'élimination. -/
theorem counterexample_unique_rectangle_without_uniqueness (v : Fin 3) (hv : v = 0 ∨ v = 1) :
    ¬ Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes (rectangleExampleState 0))
      (Effect.elim 3 v) := by
  intro h
  cases h with
  | elim hf =>
    rcases hv with rfl | rfl
    · have hσ := (rectangle_exactly_two_solutions.2 rectangleSolutionZero).mpr (Or.inl rfl)
      exact hf rectangleSolutionZero ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl
    · have hσ := (rectangle_exactly_two_solutions.2 rectangleSolutionOne).mpr (Or.inr rfl)
      exact hf rectangleSolutionOne ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

end Sudoku
