import Mathlib
import Sudoku.Basic
import Sudoku.State
import Sudoku.Step
import Sudoku.Singles

/-!
# Sudoku.Rectangles — le rectangle d'unicité

Tranche T5h de #31021, issue fille #31896 — `unique_rectangle` type 1 (le type
canonique), `hidden_rectangle` et `avoidable_rectangle` type 1 (qui exige l'unicité
de l'état **initial**, pas de l'état courant) sont formalisés ici. Les types 2-6
suivent dans le même module.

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
    donne une solution compatible distincte. Hors des coins, rien ne change.

    Le lemme est énoncé au niveau de la **géométrie** : il ne dépend que de la
    structure du rectangle et des deux valeurs échangées. Les règles d'unicité
    s'en servent toutes — le type 1, mais aussi le rectangle d'unicité caché, dont
    les prémisses sont différentes sans que l'argument d'échange change. -/
theorem RectangleGeometry.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {initial current : State ι V} (G : RectangleGeometry scopes)
    (a b : V) (hab : a ≠ b) (σ : Solution ι V)
    (hσ : State.Compatible scopes current σ) (hext : State.Extends initial current)
    (hfree : ∀ x ∈ rectangleCorners G.corner, initial x = none)
    (hvals : ∀ x ∈ rectangleCorners G.corner, σ x = a ∨ σ x = b) :
    ∃ τ, State.Compatible scopes initial τ ∧ τ ≠ σ := by
  let corners := rectangleCorners G.corner
  let τ : Solution ι V := fun x =>
    if x ∈ corners then rectangleSwap a b (σ x) else σ x
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · intro s hs x y hx hy heq
    have had := hσ.1 s hs
    -- Une valeur échangée était déjà portée par le partenaire dans la même maison.
    have mixed (p q : ι) (hp : p ∈ s) (hq : q ∈ s)
        (hpc : p ∈ corners) (hqc : q ∉ corners) (h : τ p = τ q) : False := by
      obtain ⟨z, hzs, hzc, hpz⟩ := G.partner hs hp hpc
      have hd : σ p ≠ σ z := fun e => hpz (had hp hzs e)
      have hswap : rectangleSwap a b (σ p) = σ z := by
        rcases hvals p hpc with hpa | hpb <;> rcases hvals z hzc with hza | hzb
        · exact (hd (hpa.trans hza.symm)).elim
        · simp [rectangleSwap, hpa, hzb]
        · simp [rectangleSwap, hpb, hza, hab.symm]
        · exact (hd (hpb.trans hzb.symm)).elim
      have hzq : σ z = σ q := by
        simpa only [τ, if_pos hpc, if_neg hqc, hswap] using h
      exact hqc ((had hzs hq hzq) ▸ hzc)
    by_cases hxc : x ∈ corners <;> by_cases hyc : y ∈ corners
    · apply had hx hy
      have h : rectangleSwap a b (σ x) = rectangleSwap a b (σ y) := by
        simpa only [τ, if_pos hxc, if_pos hyc] using heq
      simpa only [rectangleSwap_involutive hab] using
        congrArg (rectangleSwap a b) h
    · exact (mixed x y hx hy hxc hyc heq).elim
    · exact (mixed y x hy hx hyc hxc heq.symm).elim
    · exact had hx hy (by simpa only [τ, if_neg hxc, if_neg hyc] using heq)
  · intro x v hv
    by_cases hx : x ∈ corners
    · rw [hfree x hx] at hv
      cases hv
    · simpa only [τ, if_neg hx] using hσ.2 x v (hext x v hv)
  · intro heq
    have hmem : G.corner 3 ∈ corners := by simp [corners, rectangleCorners]
    have h := congrArg (fun f : Solution ι V => f (G.corner 3)) heq
    change τ (G.corner 3) = σ (G.corner 3) at h
    rcases hvals _ hmem with hv | hv
    · apply hab.symm
      simpa [τ, hmem, hv, rectangleSwap] using h
    · apply hab
      simpa [τ, hmem, hv, rectangleSwap, hab.symm] using h

/-- Le motif complet est mortel, pour le rectangle d'unicité : inverser les deux
    valeurs sur les quatre coins donne une solution compatible distincte. -/
theorem UniqueRectangle.exists_swapped [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangle scopes st)
    (σ : Solution ι V) (hσ : State.Compatible scopes st σ)
    (hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b) :
    ∃ τ, State.Compatible scopes st τ ∧ τ ≠ σ :=
  RectangleGeometry.exists_swapped R.geometry R.a R.b R.values_ne σ hσ
    (fun _ _ h => h) R.free hvals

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

/-! ## Rectangle d'unicité caché (`hidden_rectangle`)

Le coin `3` est la cible `D` ; le coin `0`, son diagonal, est **serré** (ses candidats
sont exactement `a` et `b`) ; les coins `1` et `2` sont les deux coins adjacents à `D`,
l'un dans sa ligne, l'autre dans sa colonne.

La valeur `a` n'a pour place, dans la ligne de `D` comme dans sa colonne, que les
coins. Si `D` valait `b`, alors `a` devrait être portée à la fois par le coin `1` et
par le coin `2` — les deux coins adjacents. Le coin serré, qui voit les deux, ne
pourrait alors porter que `b` : les quatre coins porteraient `{a, b}`, le motif mortel,
et l'unicité serait contredite.

L'argument suppose que la ligne et la colonne de `D` sont des **maisons pleines** :
`full_house_present` (cf `Sudoku.Basic`) y place toute valeur.
-/

/-- L'arête horizontale de la première ligne est celle des coins `0` et `2`. -/
theorem rectangleRowEdge_zero [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleRowEdge corner 0 = {corner 0, corner 2} := by
  simp [rectangleRowEdge]

/-- L'arête horizontale de la seconde ligne est celle des coins `1` et `3`. -/
theorem rectangleRowEdge_one [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleRowEdge corner 1 = {corner 1, corner 3} := by
  simp [rectangleRowEdge]

/-- L'arête verticale de la première colonne est celle des coins `0` et `1`. -/
theorem rectangleColEdge_zero [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleColEdge corner 0 = {corner 0, corner 1} := by
  simp [rectangleColEdge]

/-- L'arête verticale de la seconde colonne est celle des coins `2` et `3`. -/
theorem rectangleColEdge_one [DecidableEq ι] (corner : Fin 4 → ι) :
    rectangleColEdge corner 1 = {corner 2, corner 3} := by
  simp [rectangleColEdge]

/-- Les coins `0` et `1` partagent la portée `cols 0`. -/
theorem RectangleGeometry.corner01_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 0 ∈ G.cols 0 ∧ G.corner 1 ∈ G.cols 0 := by
  have h0 : G.corner 0 ∈ G.cols 0 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 0]
    simp [rectangleColEdge_zero]
  have h1 : G.corner 1 ∈ G.cols 0 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 0]
    simp [rectangleColEdge_zero]
  exact ⟨(Finset.mem_inter.mp h0).1, (Finset.mem_inter.mp h1).1⟩

/-- Les coins `1` et `3` partagent la portée `rows 1`. -/
theorem RectangleGeometry.corner13_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 1 ∈ G.rows 1 ∧ G.corner 3 ∈ G.rows 1 := by
  have h1 : G.corner 1 ∈ G.rows 1 ∩ rectangleCorners G.corner := by
    rw [G.row_cut 1]
    simp [rectangleRowEdge_one]
  have h3 : G.corner 3 ∈ G.rows 1 ∩ rectangleCorners G.corner := by
    rw [G.row_cut 1]
    simp [rectangleRowEdge_one]
  exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h3).1⟩

/-- Les coins `2` et `3` partagent la portée `cols 1`. -/
theorem RectangleGeometry.corner23_scope [DecidableEq ι] {scopes : Scopes ι}
    (G : RectangleGeometry scopes) :
    G.corner 2 ∈ G.cols 1 ∧ G.corner 3 ∈ G.cols 1 := by
  have h2 : G.corner 2 ∈ G.cols 1 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 1]
    simp [rectangleColEdge_one]
  have h3 : G.corner 3 ∈ G.cols 1 ∩ rectangleCorners G.corner := by
    rw [G.col_cut 1]
    simp [rectangleColEdge_one]
  exact ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h3).1⟩

/-- La valeur `v` n'est portée, dans la portée `s`, que par les cellules de `T` :
    aucune cellule de `s` hors de `T` n'est fixée à `v`, et `v` n'y est pas candidat. -/
def OnlyIn [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) (v : V)
    (s T : Finset ι) : Prop :=
  (∀ x ∈ s, x ∉ T → ∀ w, st x = some w → w ≠ v) ∧
  (∀ x ∈ s, x ∉ T → ¬ State.Candidate scopes st x v)

/-- Les prémisses du rectangle d'unicité caché.

    Le coin `0` est le coin **serré**, diagonal de la cible `D` = coin `3` ; les coins
    `1` et `2` sont les deux coins adjacents à `D`. La valeur `a` n'a pour place, dans
    la ligne de `D` comme dans sa colonne, que les coins : `D` ne peut donc pas
    porter `b`. -/
structure HiddenRectangle [DecidableEq ι] [Fintype V] (scopes : Scopes ι) (st : State ι V)
    where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La valeur captive. -/
  a : V
  /-- La valeur à éliminer. -/
  b : V
  /-- Les deux valeurs sont distinctes. -/
  values_ne : a ≠ b
  /-- Le coin serré a exactement les deux candidats `a` et `b`. -/
  tight : ∀ v, State.Candidate scopes st (geometry.corner 0) v ↔ v = a ∨ v = b
  /-- La cible `D` porte les deux candidats. -/
  target_cands : State.Candidate scopes st (geometry.corner 3) a ∧
    State.Candidate scopes st (geometry.corner 3) b
  /-- Aucun coin n'est fixé. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- La ligne de `D` est une maison pleine. -/
  row_full : (geometry.rows 1).card = Fintype.card V
  /-- La colonne de `D` est une maison pleine. -/
  col_full : (geometry.cols 1).card = Fintype.card V
  /-- `a` n'a pour place, dans la ligne de `D`, que les coins. -/
  a_row : OnlyIn scopes st a (geometry.rows 1) (rectangleCorners geometry.corner)
  /-- `a` n'a pour place, dans la colonne de `D`, que les coins. -/
  a_col : OnlyIn scopes st a (geometry.cols 1) (rectangleCorners geometry.corner)

/-- **Rectangle d'unicité caché.** Sous l'hypothèse d'unicité, la cible `D` ne peut
    porter la valeur `b` : l'élimination de `b` en `D` est justifiée.

    L'argument : `D` valant `b`, la valeur `a` devrait être portée par le coin de la
    ligne de `D` et par celui de sa colonne ; le coin serré, qui voit les deux, ne
    pourrait alors porter que `b`. Les quatre coins porteraient `{a, b}` — le motif
    mortel — et l'échange donnerait une seconde solution compatible. -/
theorem hidden_rectangle_elim_justified [DecidableEq ι] [DecidableEq V] [Fintype ι]
    [Fintype V] {scopes : Scopes ι} {st : State ι V} (R : HiddenRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.b) (htarget : c' = R.geometry.corner 3) :
    Justified scopes (candidateBoard scopes st) (Effect.elim c' v) := by
  subst c'
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hval' : σ (R.geometry.corner 3) = R.b := hval.trans hv
  -- La ligne de `D` est une maison pleine : `a` y est portée.
  have hrow : ∃ x ∈ R.geometry.rows 1, σ x = R.a := by
    obtain ⟨x, hx, hxv⟩ :=
      full_house_present σ (R.geometry.rows 1) R.a R.row_full
        (hstate.1 (R.geometry.rows 1) (R.geometry.houses_mem 1).1)
    exact ⟨x, hx, hxv⟩
  obtain ⟨x, hx, hxv⟩ := hrow
  -- Le porteur de `a` dans la ligne de `D` est un coin.
  have hx_corner : x ∈ rectangleCorners R.geometry.corner := by
    by_contra hnc
    have hmem : x ∈ R.geometry.rows 1 ∧ x ∉ rectangleCorners R.geometry.corner :=
      ⟨hx, hnc⟩
    have hfree : st x = none := by
      cases hfx : st x with
      | none => rfl
      | some w =>
          exfalso
          have hw : w = R.a := ((hstate.2 x w hfx).symm).trans hxv
          exact R.a_row.1 x hmem.1 hmem.2 w hfx hw
    have hcand : State.Candidate scopes st x (σ x) :=
      State.candidate_of_compatible hstate hfree
    exact (R.a_row.2 x hmem.1 hmem.2 (hxv ▸ hcand)).elim
  -- Ce coin est l'un des deux coins de la ligne de `D`.
  have hx_row : x = R.geometry.corner 1 ∨ x = R.geometry.corner 3 := by
    have hmem : x ∈ R.geometry.rows 1 ∩ rectangleCorners R.geometry.corner :=
      Finset.mem_inter.mpr ⟨hx, hx_corner⟩
    rw [R.geometry.row_cut 1] at hmem
    simp only [rectangleRowEdge_one, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hx1 : x = R.geometry.corner 1 := by
    rcases hx_row with h | h
    · exact h
    · exfalso
      have hab : R.a = R.b := (h ▸ hxv).symm.trans hval'
      exact R.values_ne hab
  have hσ1 : σ (R.geometry.corner 1) = R.a := by rw [← hx1]; exact hxv
  -- La colonne de `D` est, elle aussi, une maison pleine : `a` y est portée.
  have hcol : ∃ y ∈ R.geometry.cols 1, σ y = R.a := by
    obtain ⟨y, hy, hyv⟩ :=
      full_house_present σ (R.geometry.cols 1) R.a R.col_full
        (hstate.1 (R.geometry.cols 1) (R.geometry.houses_mem 1).2.1)
    exact ⟨y, hy, hyv⟩
  obtain ⟨y, hy, hyv⟩ := hcol
  have hy_corner : y ∈ rectangleCorners R.geometry.corner := by
    by_contra hnc
    have hmem : y ∈ R.geometry.cols 1 ∧ y ∉ rectangleCorners R.geometry.corner :=
      ⟨hy, hnc⟩
    have hfree : st y = none := by
      cases hfy : st y with
      | none => rfl
      | some w =>
          exfalso
          have hw : w = R.a := ((hstate.2 y w hfy).symm).trans hyv
          exact R.a_col.1 y hmem.1 hmem.2 w hfy hw
    have hcand : State.Candidate scopes st y (σ y) :=
      State.candidate_of_compatible hstate hfree
    exact (R.a_col.2 y hmem.1 hmem.2 (hyv ▸ hcand)).elim
  have hy_col : y = R.geometry.corner 2 ∨ y = R.geometry.corner 3 := by
    have hmem : y ∈ R.geometry.cols 1 ∩ rectangleCorners R.geometry.corner :=
      Finset.mem_inter.mpr ⟨hy, hy_corner⟩
    rw [R.geometry.col_cut 1] at hmem
    simp only [rectangleColEdge_one, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hy2 : y = R.geometry.corner 2 := by
    rcases hy_col with h | h
    · exact h
    · exfalso
      have hab : R.a = R.b := (h ▸ hyv).symm.trans hval'
      exact R.values_ne hab
  have hσ2 : σ (R.geometry.corner 2) = R.a := by rw [← hy2]; exact hyv
  -- Le coin serré ne peut porter `a` : il voit le coin `1`, qui porte `a`.
  have hne01 : σ (R.geometry.corner 0) ≠ σ (R.geometry.corner 1) := by
    intro he
    have hAD := hstate.1 (R.geometry.cols 0) (R.geometry.houses_mem 0).2.1
    have hsc := R.geometry.corner01_scope
    exact absurd (R.geometry.corner_inj (hAD hsc.1 hsc.2 he)) (by decide)
  have hcorner0 : σ (R.geometry.corner 0) = R.a ∨ σ (R.geometry.corner 0) = R.b := by
    have hcand := State.candidate_of_compatible hstate
      (R.free (R.geometry.corner 0) (by simp [rectangleCorners]))
    exact (R.tight (σ (R.geometry.corner 0))).mp hcand
  have hσ0 : σ (R.geometry.corner 0) = R.b := by
    rcases hcorner0 with h | h
    · exact absurd h (by rw [← hσ1]; exact hne01)
    · exact h
  -- Les quatre coins ne portent que `a` et `b` : le motif est mortel.
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr hσ0
    · exact Or.inl hσ1
    · exact Or.inl hσ2
    · exact Or.inr hval'
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.values_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ hstate).symm)

/-- Une élimination justifiée du rectangle d'unicité caché préserve exactement les
    solutions compatibles. -/
theorem hidden_rectangle_preserves [DecidableEq ι] [DecidableEq V] [Fintype ι] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : HiddenRectangle scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (c' : ι) (v : V)
    (hv : v = R.b) (htarget : c' = R.geometry.corner 3) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim c' v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (hidden_rectangle_elim_justified R hUniq c' v hv htarget)

/-! ## Témoin : le rectangle d'unicité caché mord sur une grille

Le modèle tient en dix cellules et trois valeurs. Les quatre coins sont les cellules
`0`, `1`, `2` et `3` ; la cible `D` est le coin `3`, son diagonal serré est le coin `0`.

- la ligne `0` est `{0, 2, 6}`, la ligne `1` est `{1, 3, 4}` — c'est la ligne de `D` ;
- la colonne `0` est `{0, 1, 7}`, la colonne `1` est `{2, 3, 5}` — c'est la colonne de `D` ;
- les blocs du modèle suivent les lignes.

Les quatre cellules fixées sont `6 = 2`, `7 = 2`, `8 = 0` et `9 = 2`. La cellule `8`,
fixée à `0`, prive `4` et `5` de la valeur `0` ; la cellule `9`, fixée à `2`, prive `4`
et `5` de la valeur `2`. Le couple `{5, 9}` verrouille alors `5` sur `1`, et `{4, 9}`
verrouille `4` sur `1`.

La valeur `a = 0` n'a pour place, dans la ligne `{1, 3, 4}` comme dans la colonne
`{2, 3, 5}`, que les coins : la cellule `4` est écartée par `8`, la cellule `5` par `8`.
-/

/-- Les portées du témoin : deux lignes, deux colonnes, deux blocs et quatre portées
    auxiliaires. -/
def hiddenRectangleScopes : Scopes (Fin 10) :=
  {({0, 2, 6} : Finset (Fin 10)), {1, 3, 4}, {0, 1, 7}, {2, 3, 5},
   {4, 8}, {4, 9}, {5, 8}, {5, 9}}

/-- L'état du témoin : `6` et `7` portent `2`, `8` porte `0`, `9` porte `2`. -/
def hiddenRectangleState : State (Fin 10) (Fin 3) :=
  fun x => if x = 6 then some 2 else if x = 7 then some 2
    else if x = 8 then some 0 else if x = 9 then some 2 else none

/-- Les quatre coins du modèle sont les cellules `0`, `1`, `2` et `3`. -/
private def hiddenRectangleCorner (i : Fin 4) : Fin 10 := ⟨i.val, by omega⟩

/-- La géométrie du témoin : la ligne `1` est `{1, 3, 4}`, la colonne `1` est `{2, 3, 5}`. -/
def hiddenRectangleGeometry : RectangleGeometry hiddenRectangleScopes where
  corner := hiddenRectangleCorner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 10 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 6} else {1, 3, 4}
  cols := fun i => if i = 0 then {0, 1, 7} else {2, 3, 5}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 4}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [hiddenRectangleScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des paires par recherche dans le type fini des portées du modèle. -/
local instance hiddenRectanglePeerDecidable (x y : Fin 10) :
    Decidable (IsPeer hiddenRectangleScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥hiddenRectangleScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des dix cellules du modèle. -/
local instance hiddenRectangleCandidateDecidable (st : State (Fin 10) (Fin 3))
    (x : Fin 10) (v : Fin 3) :
    Decidable (State.Candidate hiddenRectangleScopes st x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance hiddenRectangleCompatibleDecidable (st : State (Fin 10) (Fin 3))
    (σ : Solution (Fin 10) (Fin 3)) :
    Decidable (State.Compatible hiddenRectangleScopes st σ) :=
  decidable_of_iff
    ((∀ s : ↥hiddenRectangleScopes, ∀ x y : Fin 10,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, st x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Décision du fait qu'une valeur n'ait pour place que les coins d'une maison. -/
local instance hiddenRectangleOnlyInDecidable (st : State (Fin 10) (Fin 3))
    (v : Fin 3) (s T : Finset (Fin 10)) :
    Decidable (OnlyIn hiddenRectangleScopes st v s T) := by
  unfold OnlyIn
  infer_instance

/-- Les prémisses du rectangle d'unicité caché sur le témoin : le coin `0` est serré
    sur `{0, 1}`, la cible `3` porte les deux candidats, et `0` n'a pour place dans la
    ligne `{1, 3, 4}` ni dans la colonne `{2, 3, 5}` que les coins. -/
def hiddenRectanglePremises : HiddenRectangle hiddenRectangleScopes hiddenRectangleState where
  geometry := hiddenRectangleGeometry
  a := 0
  b := 1
  values_ne := by decide
  tight := by
    intro v
    fin_cases v <;> decide
  target_cands := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners hiddenRectangleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  row_full := by decide
  col_full := by decide
  a_row := by decide
  a_col := by decide

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem hiddenRectangle_ne {st : State (Fin 10) (Fin 3)}
    {σ : Solution (Fin 10) (Fin 3)} (hσ : State.Compatible hiddenRectangleScopes st σ)
    {x y : Fin 10} (hpeer : IsPeer hiddenRectangleScopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Les égalités et exclusions locales utilisées pour compter les solutions du témoin. -/
private theorem hiddenRectangle_constraints {σ : Solution (Fin 10) (Fin 3)}
    (hσ : State.Compatible hiddenRectangleScopes hiddenRectangleState σ) :
    σ 6 = 2 ∧ σ 7 = 2 ∧ σ 8 = 0 ∧ σ 9 = 2 ∧ σ 4 = 1 ∧ σ 5 = 1 ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 3 ≠ 1 ∧
    σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧ σ 2 ≠ σ 3 ∧
    σ 1 ≠ σ 4 ∧ σ 3 ≠ σ 4 ∧ σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 := by
  have h6 : σ 6 = 2 := hσ.2 6 2 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h8 : σ 8 = 0 := hσ.2 8 0 rfl
  have h9 : σ 9 = 2 := hσ.2 9 2 rfl
  have h4n0 : σ 4 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h4n2 : σ 4 ≠ 2 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h4 : σ 4 = 1 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → v = 1) _ h4n0 h4n2
  have h5n0 : σ 5 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h5n2 : σ 5 ≠ 2 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h5 : σ 5 = 1 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → v = 1) _ h5n0 h5n2
  refine ⟨h6, h7, h8, h9, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h7]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  · rw [← h4]; exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)
  · exact hiddenRectangle_ne hσ (by decide)

/-- L'affectation unique du témoin : les coins portent `1, 0, 0, 2`. -/
def hiddenRectangleWitnessSolution : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 2
    else if x = 4 then 1 else if x = 5 then 1 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 2

/-- Le témoin admet exactement une solution compatible. -/
theorem hiddenRectangleWitness_unique :
    State.HasUniqueSolution hiddenRectangleScopes hiddenRectangleState := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨hiddenRectangleWitnessSolution, by decide, ?_⟩
  intro σ hσ
  obtain ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n1, h01, h02, h13, h23, h14, h34, h25, h35⟩ :=
    hiddenRectangle_constraints hσ
  have h1 : σ 1 = 0 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → v ≠ 1 → v = 0) _ h1n2 (h4 ▸ h14)
  have h0 : σ 0 = 1 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → v ≠ 0 → v = 1) _ h0n2 (h1 ▸ h01)
  have h2 : σ 2 = 0 :=
    (by decide : ∀ v : Fin 3, v ≠ 2 → (1 : Fin 3) ≠ v → v = 0) _ h2n2 (h0 ▸ h02)
  have h3 : σ 3 = 2 :=
    (by decide : ∀ v : Fin 3, v ≠ 1 → (0 : Fin 3) ≠ v → v = 2) _ h3n1 (h1 ▸ h13)
  funext i
  fin_cases i <;> simp [hiddenRectangleWitnessSolution, *]

/-- La cible `D` porte les trois valeurs avant l'étape. -/
theorem hiddenRectangleWitness_target (v : Fin 3) :
    State.Candidate hiddenRectangleScopes hiddenRectangleState 3 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- Le rectangle d'unicité caché justifie l'élimination de `1` en `3` sur le témoin. -/
theorem witness_hidden_rectangle_fires :
    Justified hiddenRectangleScopes (candidateBoard hiddenRectangleScopes hiddenRectangleState)
      (Effect.elim 3 1) :=
  hidden_rectangle_elim_justified hiddenRectanglePremises hiddenRectangleWitness_unique 3 1 rfl rfl

/-- La valeur visée est candidate avant l'étape et ne l'est plus après. -/
theorem witness_hidden_rectangle_mords :
    (candidateBoard hiddenRectangleScopes hiddenRectangleState).cands 3 1 ∧
    ¬ (Effect.apply (candidateBoard hiddenRectangleScopes hiddenRectangleState)
      (Effect.elim 3 1)).cands 3 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : hiddenRectangleState 3 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    exact hiddenRectanglePremises.target_cands.2
  · simp [Effect.apply_elim]

/-! ## Contre-exemple : l'hypothèse d'unicité est nécessaire

La même grille, mais l'indice `9` vaut `1` au lieu de `2`. Les prémisses du rectangle
d'unicité caché tiennent toujours — le coin `0` est serré sur `{0, 1}`, la cible `3`
porte `1`, et `0` n'a pour place dans la ligne ni dans la colonne de la cible que les
coins. La grille a désormais **deux solutions**, dont une porte `1` en `3` : l'élimination
de `1` en `3` n'est plus justifiée. -/

/-- L'état du contre-exemple : `9` porte `1` au lieu de `2`. -/
def hiddenRectangleCounterState : State (Fin 10) (Fin 3) :=
  fun x => if x = 6 then some 2 else if x = 7 then some 2
    else if x = 8 then some 0 else if x = 9 then some 1 else none

/-- Les prémisses du rectangle d'unicité caché tiennent encore sur le contre-exemple. -/
def hiddenRectangleCounterPremises :
    HiddenRectangle hiddenRectangleScopes hiddenRectangleCounterState where
  geometry := hiddenRectangleGeometry
  a := 0
  b := 1
  values_ne := by decide
  tight := by
    intro v
    fin_cases v <;> decide
  target_cands := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners hiddenRectangleCorner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  row_full := by decide
  col_full := by decide
  a_row := by decide
  a_col := by decide

/-- Les égalités et exclusions locales du contre-exemple. -/
private theorem hiddenRectangleCounter_constraints {σ : Solution (Fin 10) (Fin 3)}
    (hσ : State.Compatible hiddenRectangleScopes hiddenRectangleCounterState σ) :
    σ 6 = 2 ∧ σ 7 = 2 ∧ σ 8 = 0 ∧ σ 9 = 1 ∧ σ 4 = 2 ∧ σ 5 = 2 ∧
    σ 0 ≠ 2 ∧ σ 1 ≠ 2 ∧ σ 2 ≠ 2 ∧ σ 3 ≠ 2 ∧
    σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧ σ 2 ≠ σ 3 ∧
    σ 2 ≠ σ 5 ∧ σ 3 ≠ σ 5 := by
  have h6 : σ 6 = 2 := hσ.2 6 2 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h8 : σ 8 = 0 := hσ.2 8 0 rfl
  have h9 : σ 9 = 1 := hσ.2 9 1 rfl
  have h4n0 : σ 4 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h4n1 : σ 4 ≠ 1 := by rw [← h9]; exact hiddenRectangle_ne hσ (by decide)
  have h4 : σ 4 = 2 := (by decide : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v = 2) _ h4n0 h4n1
  have h0n2 : σ 0 ≠ 2 := by rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  have h1n2 : σ 1 ≠ 2 := by rw [← h7]; exact hiddenRectangle_ne hσ (by decide)
  have h2n2 : σ 2 ≠ 2 := by rw [← h6]; exact hiddenRectangle_ne hσ (by decide)
  have h3n2 : σ 3 ≠ 2 := by rw [← h4]; exact hiddenRectangle_ne hσ (by decide)
  have h01 : σ 0 ≠ σ 1 := hiddenRectangle_ne hσ (by decide)
  have h02 : σ 0 ≠ σ 2 := hiddenRectangle_ne hσ (by decide)
  have h13 : σ 1 ≠ σ 3 := hiddenRectangle_ne hσ (by decide)
  have h23 : σ 2 ≠ σ 3 := hiddenRectangle_ne hσ (by decide)
  have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
    (by decide : ∀ a b c d : Fin 3,
      a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
      _ _ _ _ h0n2 h1n2 h2n2 h3n2 h01 h02 h13
  have h5n0 : σ 5 ≠ 0 := by rw [← h8]; exact hiddenRectangle_ne hσ (by decide)
  have h25 : σ 2 ≠ σ 5 := hiddenRectangle_ne hσ (by decide)
  have h35 : σ 3 ≠ σ 5 := hiddenRectangle_ne hσ (by decide)
  have h5 : σ 5 = 2 := by
    rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · exact (by decide : ∀ v : Fin 3, v ≠ 0 → (1 : Fin 3) ≠ v → v = 2) _ h5n0 (hc ▸ h25)
    · exact (by decide : ∀ v : Fin 3, v ≠ 0 → (1 : Fin 3) ≠ v → v = 2) _ h5n0 (hd ▸ h35)
  refine ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n2, h01, h02, h13, h23, h25, h35⟩

/-- Première solution du contre-exemple : la cible porte `0`. -/
def hiddenRectangleCounterSolutionZero : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 1

/-- Seconde solution du contre-exemple : la cible porte `1`, la valeur visée. -/
def hiddenRectangleCounterSolutionOne : Solution (Fin 10) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 0 else 1

/-- Le contre-exemple admet ces deux solutions, distinctes, et aucune autre. -/
theorem hiddenRectangleCounter_exactly_two_solutions :
    hiddenRectangleCounterSolutionZero ≠ hiddenRectangleCounterSolutionOne ∧
    ∀ σ, State.Compatible hiddenRectangleScopes hiddenRectangleCounterState σ ↔
      σ = hiddenRectangleCounterSolutionZero ∨ σ = hiddenRectangleCounterSolutionOne := by
  refine ⟨?_, ?_⟩
  · intro h
    have he : (0 : Fin 3) = 1 := congrArg (fun σ : Solution (Fin 10) (Fin 3) => σ 3) h
    exact absurd he (by decide)
  · intro σ
    constructor
    · intro hσ
      obtain ⟨h6, h7, h8, h9, h4, h5, h0n2, h1n2, h2n2, h3n2, h01, h02, h13, h23, h25, h35⟩ :=
        hiddenRectangleCounter_constraints hσ
      have hpattern : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 1 ∧ σ 3 = 0) ∨
          (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 0 ∧ σ 3 = 1) :=
        (by decide : ∀ a b c d : Fin 3,
          a ≠ 2 → b ≠ 2 → c ≠ 2 → d ≠ 2 → a ≠ b → a ≠ c → b ≠ d →
          (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1))
          _ _ _ _ h0n2 h1n2 h2n2 h3n2 h01 h02 h13
      rcases hpattern with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · left
        funext i
        fin_cases i <;> simp [hiddenRectangleCounterSolutionZero, *]
      · right
        funext i
        fin_cases i <;> simp [hiddenRectangleCounterSolutionOne, *]
    · rintro (rfl | rfl) <;> decide

/-- Sans unicité, la solution qui porte la valeur visée réfute l'élimination. -/
theorem counterexample_hidden_rectangle_without_uniqueness :
    ¬ Justified hiddenRectangleScopes
        (candidateBoard hiddenRectangleScopes hiddenRectangleCounterState)
        (Effect.elim 3 1) := by
  intro h
  cases h with
  | elim hf =>
    have hσ := (hiddenRectangleCounter_exactly_two_solutions.2
      hiddenRectangleCounterSolutionOne).mpr (Or.inr rfl)
    exact hf hiddenRectangleCounterSolutionOne
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-- Prémisses du rectangle évitable de type 1. Les quatre coins sont libres dans
    l'état initial, mais trois sont déjà résolus dans l'état courant : le coin `0`
    porte `b`, les coins `1` et `2` portent `a`, et la cible `3` est vide. -/
structure AvoidableRectangle [DecidableEq ι] (scopes : Scopes ι)
    (initial current : State ι V) where
  /-- Géométrie du rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- Première valeur du motif. -/
  a : V
  /-- Seconde valeur du motif, à éliminer en cible. -/
  b : V
  /-- Les deux valeurs sont distinctes. -/
  values_ne : a ≠ b
  /-- L'état courant prolonge l'état initial. -/
  current_extends_initial : State.Extends initial current
  /-- Aucun coin n'est un indice initial. -/
  initial_free : ∀ x ∈ rectangleCorners geometry.corner, initial x = none
  /-- Le coin `0` porte la seconde valeur. -/
  corner0 : current (geometry.corner 0) = some b
  /-- Le coin `1` porte la première valeur. -/
  corner1 : current (geometry.corner 1) = some a
  /-- Le coin opposé `2` porte la même valeur. -/
  corner2 : current (geometry.corner 2) = some a
  /-- La seconde valeur reste candidate à la cible vide `3`. -/
  target_candidate : State.Candidate scopes current (geometry.corner 3) b

/-- **Rectangle évitable type 1.** L'unicité de l'état initial interdit `b` dans
    la cible : si elle prenait cette valeur, les quatre coins formeraient le motif
    mortel, et l'échange produirait une seconde solution de l'état initial. -/
theorem avoidable_rectangle_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {initial current : State ι V}
    (R : AvoidableRectangle scopes initial current)
    (hUniq : State.HasUniqueSolution scopes initial) :
    Justified scopes (candidateBoard scopes current)
      (Effect.elim (R.geometry.corner 3) R.b) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes current σ := hσ.1
  have h0 : σ (R.geometry.corner 0) = R.b := hstate.2 _ R.b R.corner0
  have h1 : σ (R.geometry.corner 1) = R.a := hstate.2 _ R.a R.corner1
  have h2 : σ (R.geometry.corner 2) = R.a := hstate.2 _ R.a R.corner2
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner,
      σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inr h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr hval
  obtain ⟨τ, hτ, hne⟩ := R.geometry.exists_swapped R.a R.b R.values_ne σ hstate
    R.current_extends_initial R.initial_free hvals
  obtain ⟨σ₀, _, hunique⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((hunique τ hτ).trans (hunique σ (State.compatible_of_extends R.current_extends_initial hstate)).symm)

/-- Une élimination évitable justifiée préserve exactement les solutions compatibles
    avec l'état courant. -/
theorem avoidable_rectangle_preserves [DecidableEq ι] [DecidableEq V]
    [Fintype ι] [Fintype V] {scopes : Scopes ι} {initial current : State ι V}
    (R : AvoidableRectangle scopes initial current)
    (hUniq : State.HasUniqueSolution scopes initial) :
    Board.CompatibleSolutions scopes
      (Effect.apply (candidateBoard scopes current)
        (Effect.elim (R.geometry.corner 3) R.b))
      = Board.CompatibleSolutions scopes (candidateBoard scopes current) :=
  justified_preserves (avoidable_rectangle_elim_justified R hUniq)

/-! ## Témoin évitable et contre-témoin

Le témoin reprend le modèle fini du rectangle d'unicité : l'état initial a une
solution unique, tandis que trois coins sont résolus dans l'état courant. La cible
vaut `2` dans l'unique solution, mais `0` reste un candidat et est éliminé.
-/

def avoidableRectangleCurrentState : State (Fin 8) (Fin 3) := fun x =>
  if x = 0 then some 0 else if x = 1 then some 1 else if x = 2 then some 1
    else rectangleExampleState 2 x

local instance avoidableRectangleCandidateDecidable (st : State (Fin 8) (Fin 3))
    (x : Fin 8) (v : Fin 3) :
    Decidable (State.Candidate rectangleExampleScopes st x v) := by
  unfold State.Candidate
  infer_instance

def avoidableRectangleWitness :
    AvoidableRectangle rectangleExampleScopes (rectangleExampleState 2)
      avoidableRectangleCurrentState where
  geometry := rectangleExampleGeometry
  a := 1
  b := 0
  values_ne := by decide
  current_extends_initial := by
    intro x v hx
    by_cases h0 : x = 0
    · subst x
      simp [rectangleExampleState] at hx
    · by_cases h1 : x = 1
      · subst x
        simp [rectangleExampleState] at hx
      · by_cases h2 : x = 2
        · subst x
          simp [rectangleExampleState] at hx
        · simpa [avoidableRectangleCurrentState, h0, h1, h2] using hx
  initial_free := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x <;>
      simp [rectangleExampleState, rectangleExampleGeometry, rectangleExampleCorner]
  corner0 := by rfl
  corner1 := by rfl
  corner2 := by rfl
  target_candidate := by decide

theorem avoidable_rectangle_witness_fires :
    Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes avoidableRectangleCurrentState)
      (Effect.elim 3 0) :=
  avoidable_rectangle_elim_justified avoidableRectangleWitness rectangleWitness_unique

def avoidableRectangleCounterState : State (Fin 8) (Fin 3) := fun x =>
  if x = 0 then some 1 else if x = 1 then some 0 else if x = 2 then some 0
    else rectangleExampleState 0 x

def avoidableRectangleCounterexample :
    AvoidableRectangle rectangleExampleScopes (rectangleExampleState 0)
      avoidableRectangleCounterState where
  geometry := rectangleExampleGeometry
  a := 0
  b := 1
  values_ne := by decide
  current_extends_initial := by
    intro x v hx
    by_cases h0 : x = 0
    · subst x
      simp [rectangleExampleState] at hx
    · by_cases h1 : x = 1
      · subst x
        simp [rectangleExampleState] at hx
      · by_cases h2 : x = 2
        · subst x
          simp [rectangleExampleState] at hx
        · simpa [avoidableRectangleCounterState, h0, h1, h2] using hx
  initial_free := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x <;>
      simp [rectangleExampleState, rectangleExampleGeometry, rectangleExampleCorner]
  corner0 := by rfl
  corner1 := by rfl
  corner2 := by rfl
  target_candidate := by decide

theorem avoidable_rectangle_counterexample_not_justified :
    ¬ Justified rectangleExampleScopes (candidateBoard rectangleExampleScopes avoidableRectangleCounterState)
      (Effect.elim 3 1) := by
  intro h
  cases h with
  | elim hElim =>
      have hstate : State.Compatible rectangleExampleScopes avoidableRectangleCounterState
          rectangleSolutionOne := by
        constructor
        · exact ((rectangle_exactly_two_solutions.2 rectangleSolutionOne).mpr (Or.inr rfl)).1
        · intro x v hx
          fin_cases x <;> simp_all [avoidableRectangleCounterState, rectangleExampleState,
            rectangleSolutionOne, rectangleExampleSolution]
      exact hElim rectangleSolutionOne
        ((compatible_candidateBoard_iff _ _ _).mpr hstate) rfl

end Sudoku