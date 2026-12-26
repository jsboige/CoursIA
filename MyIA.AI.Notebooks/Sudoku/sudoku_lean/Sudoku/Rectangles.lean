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

/-! ## Rectangle d'unicité de type 2

Le type 2 du rectangle d'unicité (règle `unique_rectangle` de
`inference_trace.py`, `_ur_step`) : **deux coins lâches** portent les mêmes
trois candidats `{a, b, c}`, les **deux coins serrés** ne portent que `{a, b}`.

La conclusion du code Python est l'élimination de `c` des cases **vides qui
voient les deux coins lâches**. Sous l'hypothèse d'unicité, elle se démontre
comme celle du type 1 : une cellule qui voit les deux coins lâches ne peut pas
porter `c` — elle voit ce coin, donc elle en porte une autre valeur ; les deux
coins serrés ne portent que `a` et `b` ; les quatre coins ne portent donc que
`a` et `b`, et l'échange des deux valeurs sur les quatre coins donnerait une
seconde solution compatible. L'unicité est contredite.

Le modèle ci-dessous élimine `2` de la cellule `6`, qui voit les coins lâches
`0` et `1` par la portée `{0, 1, 6}`.
-/

/-- La prémisse du rectangle d'unicité de type 2 : deux coins lâches portant les
    mêmes trois candidats `{a, b, c}`, deux coins serrés portant `{a, b}`. -/
structure UniqueRectangleType2 [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La première valeur partagée. -/
  a : V
  /-- La seconde valeur partagée. -/
  b : V
  /-- La valeur troisième, celle que portent les coins lâches. -/
  c : V
  /-- Les deux valeurs partagées sont distinctes. -/
  ab_ne : a ≠ b
  /-- `a` et `c` sont distinctes. -/
  ac_ne : a ≠ c
  /-- `b` et `c` sont distinctes. -/
  bc_ne : b ≠ c
  /-- Aucun coin ne porte de valeur fixée. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- Les deux coins lâches. -/
  loose : Finset (Fin 4)
  /-- Les deux coins serrés. -/
  tight : Finset (Fin 4)
  /-- Il y a deux coins lâches. -/
  loose_card : loose.card = 2
  /-- Il y a deux coins serrés. -/
  tight_card : tight.card = 2
  /-- Les coins lâches et serrés couvrent les quatre coins. -/
  cover : loose ∪ tight = Finset.univ
  /-- Aucun coin n'est à la fois lâche et serré. -/
  disjoint : loose ∩ tight = ∅
  /-- Un coin lâche porte exactement `{a, b, c}`. -/
  loose_cands : ∀ i ∈ loose, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b ∨ v = c
  /-- Un coin serré porte exactement `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b

/-- **Type 2.** Sous l'hypothèse d'unicité, une cellule qui voit les deux coins
    lâches ne peut pas porter la valeur `c` : la valeur `c` est éliminée des
    cases vides qui les voient tous les deux. -/
theorem unique_rectangle_type2_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType2 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v = R.c)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i)) :
    Justified scopes (candidateBoard scopes st) (Effect.elim x v) := by
  subst v
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hmem (i : Fin 4) : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
    fin_cases i <;> simp [rectangleCorners]
  have hsplit (i : Fin 4) : i ∈ R.loose ∨ i ∈ R.tight := by
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    rw [← R.cover] at hi
    exact Finset.mem_union.mp hi
  -- Un coin lâche ne porte pas `c` : la cellule visée le porte, et deux cases qui
  -- se voient portent des valeurs distinctes.
  have hnotc (i : Fin 4) (hi : i ∈ R.loose) : σ (R.geometry.corner i) ≠ R.c := by
    intro heq
    obtain ⟨hne', s, hs, hxs, hci⟩ := hxpeer i hi
    exact hne' (hstate.1 s hs hxs hci (hval.trans heq.symm))
  -- Les quatre coins ne portent que `a` et `b`.
  have hcorner (i : Fin 4) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    rcases hsplit i with hl | ht
    · rcases (R.loose_cands i hl _).mp (State.candidate_of_compatible hstate (R.free _ (hmem i)))
        with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact absurd hc (hnotc i hl)
    · exact (R.tight_cands i ht _).mp (State.candidate_of_compatible hstate (R.free _ (hmem i)))
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- Une élimination du type 2 préserve exactement les solutions compatibles. -/
theorem unique_rectangle_type2_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType2 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v = R.c)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i)) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim x v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type2_elim_justified R hUniq x v hv hxpeer)

/-! ### Témoin du type 2

Le modèle est un treillis de douze cellules : deux lignes de trois (`{0, 2, 4}`
et `{1, 3, 5}`), deux colonnes de trois (`{0, 1, 6}` et `{2, 3, 7}`), deux blocs
de trois (`{0, 1, 8}` et `{2, 3, 9}`) et deux portées auxiliaires (`{4, 10}` et
`{4, 11}`). Les coins sont `0, 1, 2, 3` : `0` et `1` forment l'arête verticale
gauche, `2` et `3` l'arête verticale droite ; les blocs découpent donc le
rectangle selon les colonnes.

Les coins `0` et `1` sont les **lâches** (candidats `{0, 1, 2}`), les coins `2`
et `3` sont les **serrés** (candidats `{0, 1}`) : l'indice `9 = 2` les serre, car
ils sont dans la portée `{2, 3, 9}`. Les indices `10 = 1` et `11 = 2` serrent
la cellule `4`, qui n'est pas un coin. La cellule `6` voit les deux coins lâches
`0` et `1` par la portée `{0, 1, 6}` : c'est la cible de l'élimination.
-/

/-- Les portées du modèle du type 2. -/
def rectangleType2Scopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 6}, {2, 3, 7},
    {0, 1, 8}, {2, 3, 9}, {4, 10}, {4, 11}}

/-- L'état du témoin : la cellule `9` porte `2`, la cellule `10` porte `1`, la
    cellule `11` porte `2`. -/
def rectangleType2State : State (Fin 12) (Fin 3) :=
  fun x => if x = 9 then some 2 else if x = 10 then some 1 else if x = 11 then some 2 else none

/-- L'état du contre-exemple : la cellule `11` est libre. -/
def rectangleType2CounterState : State (Fin 12) (Fin 3) :=
  fun x => if x = 9 then some 2 else if x = 10 then some 1 else none

/-- Les quatre coins du modèle : `0`, `1`, `2`, `3`. -/
private def rectangleType2Corner (i : Fin 4) : Fin 12 := ⟨i.val, by omega⟩

/-- La géométrie du modèle : les blocs suivent les colonnes du rectangle. -/
def rectangleType2Geometry : RectangleGeometry rectangleType2Scopes where
  corner := rectangleType2Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 6} else {2, 3, 7}
  blocks := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inr (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType2Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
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
local instance rectangleType2PeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType2Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType2Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des douze cellules du modèle. -/
local instance rectangleType2CandidateDecidable (x : Fin 12) (v : Fin 3) :
    Decidable (State.Candidate rectangleType2Scopes rectangleType2State x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance rectangleType2CompatibleDecidable (σ : Solution (Fin 12) (Fin 3)) :
    Decidable (State.Compatible rectangleType2Scopes rectangleType2State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType2Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType2State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 2 sur le témoin : les coins `0` et `1` sont lâches, les
    coins `2` et `3` serrés, et la valeur visée est `2`. -/
def rectangleType2Premises : UniqueRectangleType2 rectangleType2Scopes rectangleType2State where
  geometry := rectangleType2Geometry
  a := 0
  b := 1
  c := 2
  ab_ne := by decide
  ac_ne := by decide
  bc_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType2Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 1}
  tight := {2, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide

/-- L'affectation unique du témoin : les coins portent `2, 1, 1, 0`. -/
def rectangleType2WitnessSolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 2 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 0 else if x = 5 then 2 else if x = 6 then 0 else if x = 7 then 2
    else if x = 8 then 0 else if x = 9 then 2 else if x = 10 then 1 else 2

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem rectangleType2_ne {σ : Solution (Fin 12) (Fin 3)}
    (hσ : State.Compatible rectangleType2Scopes rectangleType2State σ)
    {x y : Fin 12} (hpeer : IsPeer rectangleType2Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Le témoin admet exactement une solution compatible. -/
theorem rectangleType2Witness_unique :
    State.HasUniqueSolution rectangleType2Scopes rectangleType2State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType2WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h9 : σ 9 = 2 := hσ.2 9 2 rfl
  have h10 : σ 10 = 1 := hσ.2 10 1 rfl
  have h11 : σ 11 = 2 := hσ.2 11 2 rfl
  have h4 : σ 4 = 0 := by
    have h4a : σ 4 ≠ 1 := by rw [← h10]; exact rectangleType2_ne hσ (by decide)
    have h4b : σ 4 ≠ 2 := by rw [← h11]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h4a h4b
  have h2 : σ 2 = 1 := by
    have h2a : σ 2 ≠ 0 := by rw [← h4]; exact rectangleType2_ne hσ (by decide)
    have h2b : σ 2 ≠ 2 := by rw [← h9]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1) _ h2a h2b
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h9]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h3a h3b
  have h0 : σ 0 = 2 := by
    have h0a : σ 0 ≠ 0 := by rw [← h4]; exact rectangleType2_ne hσ (by decide)
    have h0b : σ 0 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h0a h0b
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 2 → z = 1) _ h1a h1b
  have h5 : σ 5 = 2 := by
    have h5a : σ 5 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h5b : σ 5 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h5a h5b
  have h6 : σ 6 = 0 := by
    have h6a : σ 6 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h6a h6b
  have h7 : σ 7 = 2 := by
    have h7a : σ 7 ≠ 0 := by rw [← h3]; exact rectangleType2_ne hσ (by decide)
    have h7b : σ 7 ≠ 1 := by rw [← h2]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 0 → z ≠ 1 → z = 2) _ h7a h7b
  have h8 : σ 8 = 0 := by
    have h8a : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType2_ne hσ (by decide)
    have h8b : σ 8 ≠ 2 := by rw [← h0]; exact rectangleType2_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 3, z ≠ 1 → z ≠ 2 → z = 0) _ h8a h8b
  funext i
  fin_cases i <;> simp [rectangleType2WitnessSolution, *]

/-- La cellule `6` porte exactement les trois candidats avant l'étape. -/
theorem rectangleType2Witness_target (v : Fin 3) :
    State.Candidate rectangleType2Scopes rectangleType2State 6 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases v <;> decide

/-- La cellule `6` voit les deux coins lâches. -/
theorem rectangleType2Witness_peer (i : Fin 4) (hi : i ∈ ({0, 1} : Finset (Fin 4))) :
    IsPeer rectangleType2Scopes 6 (rectangleType2Corner i) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide

/-- Le type 2 justifie l'élimination de `2` en `6` sur le témoin. -/
theorem rectangleType2Witness_fires :
    Justified rectangleType2Scopes (candidateBoard rectangleType2Scopes rectangleType2State)
      (Effect.elim 6 2) :=
  unique_rectangle_type2_elim_justified rectangleType2Premises rectangleType2Witness_unique 6 2 rfl
    rectangleType2Witness_peer

/-- La valeur `2` est candidate en `6` avant l'étape et ne l'est plus après. -/
theorem rectangleType2Witness_mords :
    (candidateBoard rectangleType2Scopes rectangleType2State).cands 6 2 ∧
    ¬ (Effect.apply (candidateBoard rectangleType2Scopes rectangleType2State)
      (Effect.elim 6 2)).cands 6 2 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType2State 6 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Contre-exemple : omettre l'hypothèse d'unicité

La cellule `11` devient libre : le motif reste le même — les coins `0` et `1`
portent toujours `{0, 1, 2}`, les coins `2` et `3` toujours `{0, 1}` — mais la
grille admet deux solutions, dont une porte la valeur visée `2` en `6`.
L'élimination n'est alors plus justifiée.
-/

/-- Décision des candidats sur l'état du contre-exemple. -/
local instance rectangleType2CounterCandidateDecidable (x : Fin 12) (v : Fin 3) :
    Decidable (State.Candidate rectangleType2Scopes rectangleType2CounterState x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité sur l'état du contre-exemple. -/
local instance rectangleType2CounterCompatibleDecidable (σ : Solution (Fin 12) (Fin 3)) :
    Decidable (State.Compatible rectangleType2Scopes rectangleType2CounterState σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType2Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType2CounterState x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 2 sur l'état du contre-exemple : le motif est le même,
    la cellule `11` est simplement libre. -/
def rectangleType2CounterPremises :
    UniqueRectangleType2 rectangleType2Scopes rectangleType2CounterState where
  geometry := rectangleType2Geometry
  a := 0
  b := 1
  c := 2
  ab_ne := by decide
  ac_ne := by decide
  bc_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType2Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 1}
  tight := {2, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide

/-- Première solution du contre-exemple : la cellule `6` porte la valeur visée `2`. -/
def rectangleType2DeadlySolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 2 else if x = 6 then 2 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 2 else if x = 10 then 1 else 0

/-- Seconde solution du contre-exemple : la cellule `6` porte `0`. -/
def rectangleType2OtherSolution : Solution (Fin 12) (Fin 3) :=
  fun x => if x = 0 then 2 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 0 else if x = 5 then 2 else if x = 6 then 0 else if x = 7 then 2
    else if x = 8 then 0 else if x = 9 then 2 else if x = 10 then 1 else 1

/-- Les deux solutions du contre-exemple sont distinctes. -/
theorem rectangleType2_two_solutions :
    rectangleType2DeadlySolution ≠ rectangleType2OtherSolution := by
  intro h
  have he : (2 : Fin 3) = 0 := congrArg (fun σ : Solution (Fin 12) (Fin 3) => σ 6) h
  exact absurd he (by decide)

/-- Sans unicité, la solution qui porte la valeur visée réfute l'élimination. -/
theorem rectangleType2Counter_not_justified :
    ¬ Justified rectangleType2Scopes
        (candidateBoard rectangleType2Scopes rectangleType2CounterState)
      (Effect.elim 6 2) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType2Scopes rectangleType2CounterState
        rectangleType2DeadlySolution := by decide
    exact hf rectangleType2DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-! ## Rectangle d'unicité de type 3

Le type 3 du rectangle d'unicité (règle `unique_rectangle` de
`inference_trace.py`, fonction `_ur_step`) : **deux coins lâches alignés** sur
une même ligne, un ensemble `E` de valeurs supplémentaires (les candidats des
deux coins lâches moins les deux valeurs partagées `a` et `b`), et `|E| - 1`
cases de cette ligne dont les candidats sont inclus dans `E`.

La conclusion du code Python est l'élimination de `E` des cases qui voient les
deux coins lâches **et** ces `|E| - 1` cases. Sous l'hypothèse d'unicité, elle
se démontre comme celle du type 1 : si une case visée portait une valeur `v` de
`E`, les `|E| - 1` cases de la ligne occuperaient exactement les `|E| - 1`
autres valeurs de `E` — elles sont distinctes, toutes dans la même ligne — ;
les deux coins lâches, qui les voient, ne porteraient donc plus aucune valeur
de `E`, et la valeur `v` elle-même leur est interdite (ils voient la case
visée) ; les coins lâches ne porteraient plus que `a` et `b`. Les coins serrés
portent `a` et `b` par prémisse : les quatre coins ne porteraient que `a` et
`b`, et l'échange des deux valeurs sur les quatre coins donnerait une seconde
solution compatible. L'unicité serait contredite.

Le modèle ci-dessous élimine `2` de la cellule `6`, qui voit les coins lâches
`0` et `2` et la case `4` de leur ligne.
-/

/-- La prémisse du rectangle d'unicité de type 3 : deux coins lâches alignés
    sur une ligne, deux coins serrés, un ensemble de valeurs supplémentaires
    `E`, et `|E| - 1` cases de la ligne dont les candidats sont inclus dans `E`. -/
structure UniqueRectangleType3 [DecidableEq ι] (scopes : Scopes ι) (st : State ι V) where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La première valeur partagée. -/
  a : V
  /-- La seconde valeur partagée. -/
  b : V
  /-- Les deux valeurs partagées sont distinctes. -/
  ab_ne : a ≠ b
  /-- Aucun coin ne porte de valeur fixée. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- Les deux coins lâches. -/
  loose : Finset (Fin 4)
  /-- Les deux coins serrés. -/
  tight : Finset (Fin 4)
  /-- Il y a deux coins lâches. -/
  loose_card : loose.card = 2
  /-- Il y a deux coins serrés. -/
  tight_card : tight.card = 2
  /-- Les coins lâches et serrés couvrent les quatre coins. -/
  cover : loose ∪ tight = Finset.univ
  /-- Aucun coin n'est à la fois lâche et serré. -/
  disjoint : loose ∩ tight = ∅
  /-- La ligne qui porte les deux coins lâches. -/
  line : Finset ι
  /-- La ligne est une portée de la grille. -/
  line_mem : line ∈ scopes
  /-- Les coins lâches sont sur la ligne. -/
  loose_mem : ∀ i ∈ loose, geometry.corner i ∈ line
  /-- Les valeurs supplémentaires, hors `a` et `b`. -/
  extras : Finset V
  /-- Aucune valeur supplémentaire n'est `a` ni `b`. -/
  extras_ne : ∀ v ∈ extras, v ≠ a ∧ v ≠ b
  /-- Il y a au moins deux valeurs supplémentaires. -/
  extras_two : 2 ≤ extras.card
  /-- Un coin lâche ne porte que `a`, `b` ou une valeur supplémentaire. -/
  loose_cands : ∀ i ∈ loose, ∀ v,
    State.Candidate scopes st (geometry.corner i) v → v = a ∨ v = b ∨ v ∈ extras
  /-- Un coin serré porte exactement `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ v,
    State.Candidate scopes st (geometry.corner i) v ↔ v = a ∨ v = b
  /-- Les `|E| - 1` cases de la ligne. -/
  extraCells : Finset ι
  /-- Ces cases sont sur la ligne. -/
  extraCells_mem : extraCells ⊆ line
  /-- Aucune de ces cases n'est un coin. -/
  extraCells_corners : extraCells ∩ rectangleCorners geometry.corner = ∅
  /-- Aucune de ces cases ne porte de valeur fixée. -/
  extraCells_free : ∀ x ∈ extraCells, st x = none
  /-- Les candidats de ces cases sont des valeurs supplémentaires. -/
  extraCells_cands : ∀ x ∈ extraCells, ∀ v,
    State.Candidate scopes st x v → v ∈ extras
  /-- Il y a `|E| - 1` de ces cases. -/
  extraCells_card : extraCells.card = extras.card - 1

/-- **Type 3.** Sous l'hypothèse d'unicité, une valeur `v` des valeurs
    supplémentaires ne peut pas être portée par une case qui voit les deux
    coins lâches et les `|E| - 1` cases de la ligne : la valeur `v` est
    éliminée de ces cases. -/
theorem unique_rectangle_type3_elim_justified [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType3 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v ∈ R.extras)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i))
    (hxcell : ∀ y ∈ R.extraCells, IsPeer scopes x y) :
    Justified scopes (candidateBoard scopes st) (Effect.elim x v) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  have hmem (i : Fin 4) : R.geometry.corner i ∈ rectangleCorners R.geometry.corner := by
    fin_cases i <;> simp [rectangleCorners]
  have hsplit (i :Fin 4) : i ∈ R.loose ∨ i ∈ R.tight := by
    have hi : i ∈ Finset.univ := Finset.mem_univ i
    rw [← R.cover] at hi
    exact Finset.mem_union.mp hi
  -- La ligne est une portée : deux cases distinctes de la ligne portent des
  -- valeurs distinctes.
  have hline : ∀ u v, u ∈ R.line → v ∈ R.line → σ u = σ v → u = v := by
    intro u v hu hv hEq
    exact hstate.1 R.line R.line_mem hu hv hEq
  -- Une case de la ligne porte une valeur de `E`, et jamais la valeur visée.
  have hextras (y : ι) (hy : y ∈ R.extraCells) : σ y ∈ R.extras.erase v := by
    have hcand : State.Candidate scopes st y (σ y) :=
      State.candidate_of_compatible hstate (R.extraCells_free y hy)
    have hinE : σ y ∈ R.extras := R.extraCells_cands y hy _ hcand
    refine Finset.mem_erase.mpr ⟨?_, hinE⟩
    intro hEq
    obtain ⟨hne, s, hs, hxy, hyy⟩ := hxcell y hy
    exact hne (hstate.1 s hs hxy hyy (hval.trans hEq.symm))
  -- L'image des cases de la ligne est exactement `E` privé de la valeur visée.
  have hinj : Set.InjOn σ R.extraCells := by
    intro y1 hy1 y2 hy2 hEq
    exact hline y1 y2 (R.extraCells_mem hy1) (R.extraCells_mem hy2) hEq
  have hcardimg : (R.extraCells.image σ).card = R.extraCells.card :=
    Finset.card_image_of_injOn hinj
  have hcarderase : (R.extras.erase v).card = R.extras.card - 1 :=
    Finset.card_erase_of_mem hv
  have himg : R.extraCells.image σ = R.extras.erase v := by
    refine Finset.eq_of_subset_of_card_le (by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact hextras y hy) ?_
    rw [hcardimg, hcarderase, R.extraCells_card]
  -- Un coin lâche n'est pas une des cases de la ligne.
  have hcorner_ne (i : Fin 4) (hi : i ∈ R.loose) (y : ι) (hy : y ∈ R.extraCells) :
      R.geometry.corner i ≠ y := by
    intro hEq
    have hnot : R.geometry.corner i ∉ R.extraCells := by
      intro hmem2
      have hmem3 : R.geometry.corner i ∈ R.extraCells ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hmem2, hmem i⟩
      rw [R.extraCells_corners] at hmem3
      simp at hmem3
    exact hnot (hEq ▸ hy)
  -- Un coin lâche ne porte que `a` ou `b` : il ne voit ni la valeur visée, ni
  -- les valeurs portées par les cases de la ligne.
  have hloose (i : Fin 4) (hi : i ∈ R.loose) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    have hcand : State.Candidate scopes st (R.geometry.corner i) (σ (R.geometry.corner i)) :=
      State.candidate_of_compatible hstate (R.free _ (hmem i))
    rcases R.loose_cands i hi _ hcand with ha | hb | hE
    · exact Or.inl ha
    · exact Or.inr hb
    have hnotv : σ (R.geometry.corner i) ≠ v := by
      obtain ⟨hne, s, hs, hxy, hci⟩ := hxpeer i hi
      intro hEq
      exact hne (hstate.1 s hs hxy hci (hval.trans hEq.symm))
    have hnotE : σ (R.geometry.corner i) ∉ R.extras.erase v := by
      intro hmem2
      have himgmem : σ (R.geometry.corner i) ∈ R.extraCells.image σ := by
        rw [himg]
        exact hmem2
      rcases Finset.mem_image.mp himgmem with ⟨y, hy, hEq⟩
      have hEq' : R.geometry.corner i = y :=
        hline _ _ (R.loose_mem i hi) (R.extraCells_mem hy) hEq.symm
      exact hcorner_ne i hi y hy hEq'
    have hsplitE : σ (R.geometry.corner i) = v ∨
        σ (R.geometry.corner i) ∈ R.extras.erase v := by
      by_cases hv' : σ (R.geometry.corner i) = v
      · exact Or.inl hv'
      · exact Or.inr (Finset.mem_erase.mpr ⟨hv', hE⟩)
    exact hsplitE.elim (fun hEq => (hnotv hEq).elim)
      (fun hmem => (hnotE hmem).elim)
  -- Les quatre coins ne portent que `a` et `b`.
  have hcorner (i : Fin 4) :
      σ (R.geometry.corner i) = R.a ∨ σ (R.geometry.corner i) = R.b := by
    rcases hsplit i with hl | ht
    · exact hloose i hl
    · have hcand : State.Candidate scopes st (R.geometry.corner i) (σ (R.geometry.corner i)) :=
        State.candidate_of_compatible hstate (R.free _ (hmem i))
      exact (R.tight_cands i ht _).mp hcand
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- Une élimination du type 3 préserve exactement les solutions compatibles. -/
theorem unique_rectangle_type3_preserves [DecidableEq ι] [DecidableEq V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType3 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (x : ι) (v : V)
    (hv : v ∈ R.extras)
    (hxpeer : ∀ i ∈ R.loose, IsPeer scopes x (R.geometry.corner i))
    (hxcell : ∀ y ∈ R.extraCells, IsPeer scopes x y) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim x v))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type3_elim_justified R hUniq x v hv hxpeer hxcell)

/-! ### Témoin du type 3

Le modèle est un treillis de douze cellules : deux lignes de trois (`{0, 2, 4}`
et `{1, 3, 5}`), deux colonnes de trois (`{0, 1, 8}` et `{2, 3, 9}`), deux blocs
de trois (`{0, 2, 6}` et `{1, 3, 7}`) et des portées auxiliaires
(`{4, 6, 8}`, `{4, 10}`, `{4, 11}`, `{4, 5, 9}`, `{4, 6, 10}`, `{9, 10}`,
`{9, 7}`). Les coins sont `0, 1, 2, 3` : `0` et `2` forment l'arête horizontale
supérieure, `1` et `3` l'arête horizontale inférieure ; les blocs découpent
donc le rectangle selon les lignes.

Les coins `0` et `2` sont les **lâches** (candidats `{0, 1, 2, 3}`), les coins
`1` et `3` sont les **serrés** (candidats `{0, 1}`) : les indices `5 = 3` et
`7 = 2` les serrent. La cellule `4` est la seule case de la ligne `{0, 2, 4}`
qui ne soit pas un coin : ses candidats se réduisent à `{2}` par les indices
`10 = 0` et `11 = 1`, et `{4, 5, 9}` la serre aussi. Les valeurs
supplémentaires sont donc `E = {2, 3}`, et `|E| - 1 = 1` case de la ligne.
La cellule `6` voit les deux coins lâches `0` et `2` par la portée
`{0, 2, 6}` et la case `4` par `{4, 6, 8}` : c'est la cible de l'élimination.
-/

/-- Les portées du modèle du type 3. -/
def rectangleType3Scopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 8}, {4, 10}, {4, 11}, {4, 5, 9}, {4, 6, 10}, {9, 10}, {9, 7}}

/-- L'état du témoin : la cellule `5` porte `3`, la cellule `7` porte `2`, la
    cellule `10` porte `0`, la cellule `11` porte `1`. -/
def rectangleType3State : State (Fin 12) (Fin 4) :=
  fun x => if x = 5 then some 3 else if x = 7 then some 2 else if x = 10 then some 0
    else if x = 11 then some 1 else none

/-- Les quatre coins du modèle : `0`, `1`, `2`, `3`. -/
private def rectangleType3Corner (i : Fin 4) : Fin 12 := ⟨i.val, by omega⟩

/-- La géométrie du modèle : les blocs suivent les lignes du rectangle. -/
def rectangleType3Geometry : RectangleGeometry rectangleType3Scopes where
  corner := rectangleType3Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType3Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des paires par recherche dans le type fini des portées du modèle. -/
local instance rectangleType3PeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType3Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType3Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des douze cellules du modèle. -/
local instance rectangleType3CandidateDecidable (x : Fin 12) (v : Fin 4) :
    Decidable (State.Candidate rectangleType3Scopes rectangleType3State x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance rectangleType3CompatibleDecidable (σ : Solution (Fin 12) (Fin 4)) :
    Decidable (State.Compatible rectangleType3Scopes rectangleType3State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType3Scopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType3State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 3 sur le témoin : les coins `0` et `2` sont lâches, les
    coins `1` et `3` serrés, la ligne est `{0, 2, 4}`, les valeurs
    supplémentaires `{2, 3}` et la case de la ligne est `4`. -/
def rectangleType3Premises : UniqueRectangleType3 rectangleType3Scopes rectangleType3State where
  geometry := rectangleType3Geometry
  a := 0
  b := 1
  ab_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType3Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  line := {0, 2, 4}
  line_mem := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  extras := {2, 3}
  extras_ne := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  extras_two := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  extraCells := {4}
  extraCells_mem := by decide
  extraCells_corners := by decide
  extraCells_free := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    rfl
  extraCells_cands := by
    intro x hx v
    simp only [Finset.mem_singleton] at hx
    subst x
    fin_cases v <;> decide
  extraCells_card := by decide

/-- L'affectation unique du témoin : les coins portent `0, 1, 3, 0`. -/
def rectangleType3WitnessSolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 3 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem rectangleType3_ne {σ : Solution (Fin 12) (Fin 4)}
    (hσ : State.Compatible rectangleType3Scopes rectangleType3State σ)
    {x y : Fin 12} (hpeer : IsPeer rectangleType3Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Le témoin admet exactement une solution compatible. -/
theorem rectangleType3Witness_unique :
    State.HasUniqueSolution rectangleType3Scopes rectangleType3State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType3WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h5 : σ 5 = 3 := hσ.2 5 3 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h10 : σ 10 = 0 := hσ.2 10 0 rfl
  have h11 : σ 11 = 1 := hσ.2 11 1 rfl
  have h4 : σ 4 = 2 := by
    have h4a : σ 4 ≠ 0 := by rw [← h10]; exact rectangleType3_ne hσ (by decide)
    have h4b : σ 4 ≠ 1 := by rw [← h11]; exact rectangleType3_ne hσ (by decide)
    have h4c : σ 4 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 3 → z = 2) _ h4a h4b h4c
  have h9 : σ 9 = 1 := by
    have h9a : σ 9 ≠ 0 := by rw [← h10]; exact rectangleType3_ne hσ (by decide)
    have h9b : σ 9 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h9c : σ 9 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h9a h9b h9c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h9]; exact rectangleType3_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h3c : σ 3 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h3a h3b h3c
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType3_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h7]; exact rectangleType3_ne hσ (by decide)
    have h1c : σ 1 ≠ 3 := by rw [← h5]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h1a h1b h1c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 0 := by rw [← h3]; exact rectangleType3_ne hσ (by decide)
    have h2b : σ 2 ≠ 1 := by rw [← h9]; exact rectangleType3_ne hσ (by decide)
    have h2c : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h2a h2b h2c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 1 := by rw [← h1]; exact rectangleType3_ne hσ (by decide)
    have h0b : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    have h0c : σ 0 ≠ 3 := by rw [← h2]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h0a h0b h0c
  have h8 : σ 8 = 3 := by
    have h8a : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType3_ne hσ (by decide)
    have h8b : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType3_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h8a h8b h8c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 0 := by rw [← h0]; exact rectangleType3_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType3_ne hσ (by decide)
    have h6c : σ 6 ≠ 3 := by rw [← h2]; exact rectangleType3_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h6a h6b h6c
  funext i
  fin_cases i <;> simp [rectangleType3WitnessSolution, *]

/-- La cellule `6` porte exactement les trois candidats avant l'étape. -/
theorem rectangleType3Witness_target (v : Fin 4) :
    State.Candidate rectangleType3Scopes rectangleType3State 6 v ↔
      v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

/-- La cellule `6` voit les deux coins lâches. -/
theorem rectangleType3Witness_peer (i : Fin 4) (hi : i ∈ ({0, 2} : Finset (Fin 4))) :
    IsPeer rectangleType3Scopes 6 (rectangleType3Corner i) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide

/-- La cellule `6` voit la case de la ligne. -/
theorem rectangleType3Witness_cell_peer (y : Fin 12) (hy : y ∈ ({4} : Finset (Fin 12))) :
    IsPeer rectangleType3Scopes 6 y := by
  simp only [Finset.mem_singleton] at hy
  subst y
  decide

/-- Le type 3 justifie l'élimination de `2` en `6` sur le témoin. -/
theorem rectangleType3Witness_fires :
    Justified rectangleType3Scopes (candidateBoard rectangleType3Scopes rectangleType3State)
      (Effect.elim 6 2) :=
  unique_rectangle_type3_elim_justified rectangleType3Premises rectangleType3Witness_unique 6 2
    (by decide) rectangleType3Witness_peer rectangleType3Witness_cell_peer

/-- La valeur `2` est candidate en `6` avant l'étape et ne l'est plus après. -/
theorem rectangleType3Witness_mords :
    (candidateBoard rectangleType3Scopes rectangleType3State).cands 6 2 ∧
    ¬ (Effect.apply (candidateBoard rectangleType3Scopes rectangleType3State)
      (Effect.elim 6 2)).cands 6 2 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType3State 6 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Contre-exemple : omettre l'hypothèse d'unicité

Le modèle perd les portées `{4, 6, 8}`, `{4, 5, 9}`, `{9, 10}` et `{9, 7}` : le
motif reste le même — les coins `0` et `2` portent toujours `{0, 1, 2, 3}`, les
coins `1` et `3` toujours `{0, 1}`, la case `4` porte `{2, 3}` — mais la grille
admet deux solutions, dont une porte la valeur `3` en `6`. L'élimination n'est
alors plus justifiée.
-/

/-- Les portées du contre-exemple : deux portées de moins, qui libèrent `9`. -/
def rectangleType3CounterScopes : Scopes (Fin 12) :=
  {({0, 2, 4} : Finset (Fin 12)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 10}, {4, 10}, {4, 11}}

/-- La géométrie du contre-exemple : mêmes maisons, portées en moins. -/
def rectangleType3CounterGeometry : RectangleGeometry rectangleType3CounterScopes where
  corner := rectangleType3Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 12 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType3CounterScopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des pairs sur les portées du contre-exemple. -/
local instance rectangleType3CounterPeerDecidable (x y : Fin 12) :
    Decidable (IsPeer rectangleType3CounterScopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType3CounterScopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats sur les portées du contre-exemple. -/
local instance rectangleType3CounterCandidateDecidable (x : Fin 12) (v : Fin 4) :
    Decidable (State.Candidate rectangleType3CounterScopes rectangleType3State x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité sur les portées du contre-exemple. -/
local instance rectangleType3CounterCompatibleDecidable (σ : Solution (Fin 12) (Fin 4)) :
    Decidable (State.Compatible rectangleType3CounterScopes rectangleType3State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType3CounterScopes, ∀ x y : Fin 12,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType3State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 3 sur le contre-exemple : le motif est le même, la
    portée `{4, 5, 9}` a disparu. -/
def rectangleType3CounterPremises :
    UniqueRectangleType3 rectangleType3CounterScopes rectangleType3State where
  geometry := rectangleType3CounterGeometry
  a := 0
  b := 1
  ab_ne := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType3Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  line := {0, 2, 4}
  line_mem := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  extras := {2, 3}
  extras_ne := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  extras_two := by decide
  loose_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  extraCells := {4}
  extraCells_mem := by decide
  extraCells_corners := by decide
  extraCells_free := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    rfl
  extraCells_cands := by
    intro x hx v
    simp only [Finset.mem_singleton] at hx
    subst x
    fin_cases v <;> decide
  extraCells_card := by decide

/-- Première solution du contre-exemple : la cellule `6` porte la valeur visée `3`. -/
def rectangleType3DeadlySolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 2 else if x = 10 then 0 else 1

/-- Seconde solution du contre-exemple : la cellule `6` porte `1`. -/
def rectangleType3OtherSolution : Solution (Fin 12) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else if x = 3 then 0
    else if x = 4 then 3 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- Les deux solutions du contre-exemple sont distinctes. -/
theorem rectangleType3_two_solutions :
    rectangleType3DeadlySolution ≠ rectangleType3OtherSolution := by
  intro h
  have he : (3 : Fin 4) = 1 := congrArg (fun σ : Solution (Fin 12) (Fin 4) => σ 6) h
  exact absurd he (by decide)

/-- Sans unicité, la solution qui porte la valeur visée réfute l'élimination. -/
theorem rectangleType3Counter_not_justified :
    ¬ Justified rectangleType3CounterScopes
        (candidateBoard rectangleType3CounterScopes rectangleType3State)
      (Effect.elim 6 3) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType3CounterScopes rectangleType3State
        rectangleType3DeadlySolution := by decide
    exact hf rectangleType3DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

/-! ## Rectangle d'unicité de type 4

Le type 4 du rectangle d'unicité (règle `unique_rectangle` de
`inference_trace.py`, fonction `_ur_step`) : **deux coins lâches alignés** dans
une portée qui les contient tous les deux, et une valeur `v` (l'une de `a`,
`b`) dont la **seule place possible** dans cette portée est l'un des deux coins
lâches.

La conclusion du code Python est l'élimination de l'autre valeur `w` des deux
coins lâches. Sous l'hypothèse d'unicité, elle se démontre comme celle du
type 1 : la portée est une **maison pleine** — autant de cellules que de
valeurs — donc la valeur `v` y est placée, et sa seule place possible est l'un
des deux coins lâches ; si l'un des coins lâches portait `w`, les quatre coins ne
porteraient que `a` et `b`, et l'échange des deux valeurs sur les quatre coins
donnerait une seconde solution compatible. L'unicité serait contredite.

Deux conditions sont nécessaires, et le code Python les vérifie désormais :

- la portée **porte** la valeur `v` : au moins une case vide de la portée peut
  la prendre. Sans cette condition, le filtre qui retient les cases vides
  porteuses de `v` est vide et la règle se déclenche à vide ;
- **aucune case fixée** de la portée ne porte `v` : la valeur y serait déjà
  placée, l'argument d'échange ne vaudrait plus, et l'élimination de `w` serait
  fausse.

Le témoin ci-dessous est un treillis de treize cellules ; la portée des coins
lâches `{0, 2, 4, 12}` est une maison pleine (quatre cellules pour quatre
valeurs), les coins `0` et `2` sont les lâches, les coins `1` et `3` les serrés,
et la valeur `0` n'a d'autre place dans la portée que les deux coins lâches.
-/

/-- La prémisse du rectangle d'unicité de type 4 : deux coins lâches alignés
    dans une portée « maison pleine », et une valeur `v` dont la seule place
    dans cette portée est l'un des deux coins lâches. -/
structure UniqueRectangleType4 [DecidableEq ι] [Fintype ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La première valeur partagée. -/
  a : V
  /-- La seconde valeur partagée. -/
  b : V
  /-- Les deux valeurs partagées sont distinctes. -/
  ab_ne : a ≠ b
  /-- La valeur confinée dans la portée. -/
  v : V
  /-- La valeur éliminée des coins lâches. -/
  w : V
  /-- Les deux valeurs sont distinctes. -/
  vw_ne : v ≠ w
  /-- Les deux valeurs sont les deux valeurs partagées. -/
  vw_pair : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
  /-- Aucun coin ne porte de valeur fixée. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- Les deux coins lâches. -/
  loose : Finset (Fin 4)
  /-- Les deux coins serrés. -/
  tight : Finset (Fin 4)
  /-- Il y a deux coins lâches. -/
  loose_card : loose.card = 2
  /-- Il y a deux coins serrés. -/
  tight_card : tight.card = 2
  /-- Les coins lâches et serrés couvrent les quatre coins. -/
  cover : loose ∪ tight = Finset.univ
  /-- Aucun coin n'est à la fois lâche et serré. -/
  disjoint : loose ∩ tight = ∅
  /-- La ligne qui porte les deux coins lâches. -/
  rowIdx : Fin 2
  /-- Les coins lâches sont alignés : ils sont l'arête de la ligne `rowIdx`. -/
  loose_row : ∀ i ∈ loose, geometry.corner i ∈ rectangleRowEdge geometry.corner rowIdx
  /-- La portée qui contient les deux coins lâches. -/
  unit : Finset ι
  /-- La portée est une portée de la grille. -/
  unit_mem : unit ∈ scopes
  /-- La portée est une maison pleine : autant de cellules que de valeurs. -/
  unit_card : unit.card = Fintype.card V
  /-- Les coins lâches sont dans la portée. -/
  loose_mem : ∀ i ∈ loose, geometry.corner i ∈ unit
  /-- Un coin serré porte exactement `{a, b}`. -/
  tight_cands : ∀ i ∈ tight, ∀ val,
    State.Candidate scopes st (geometry.corner i) val ↔ val = a ∨ val = b
  /-- Un coin lâche porte les deux valeurs partagées. -/
  loose_cands : ∀ i ∈ loose,
    State.Candidate scopes st (geometry.corner i) a ∧
      State.Candidate scopes st (geometry.corner i) b
  /-- La valeur `v` n'a d'autre place dans la portée que les deux coins lâches. -/
  confined : ∀ x ∈ unit, st x = none → State.Candidate scopes st x v →
    ∃ i ∈ loose, geometry.corner i = x
  /-- Aucune case fixée de la portée ne porte `v`. -/
  no_fixed : ∀ x ∈ unit, st x ≠ some v
  /-- La portée porte la valeur `v` : au moins une case vide peut la prendre. -/
  nonvacuous : ∃ x ∈ unit, st x = none ∧ State.Candidate scopes st x v

/-- **Type 4.** Sous l'hypothèse d'unicité, la valeur `w` ne peut pas être
    portée par l'un des deux coins lâches : elle y est éliminée. -/
theorem unique_rectangle_type4_elim_justified [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType4 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i ∈ R.loose)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  -- La portée est une maison pleine : la valeur `v` y est placée.
  have hpres : PresentIn σ R.unit R.v :=
    full_house_present σ R.unit R.v R.unit_card (hstate.1 R.unit R.unit_mem)
  rcases hpres with ⟨x, hxunit, hxv⟩
  -- La case qui porte `v` est vide : aucune case fixée de la portée ne porte `v`.
  have hxfree : st x = none := by
    by_cases hx : st x = none
    · exact hx
    · exfalso
      have hsome : st x = some R.v := by
        cases hx' : st x with
        | none => exact absurd hx' hx
        | some w' =>
            have hw' : w' = R.v := (hstate.2 x w' hx').symm.trans hxv
            exact congrArg some hw'
      exact R.no_fixed x hxunit hsome
  -- `v` est donc candidate de `x`, et `x` est un coin lâche.
  have hcand : State.Candidate scopes st x R.v := by
    rw [hxv.symm]
    exact State.candidate_of_compatible hstate hxfree
  have hxloose : ∃ j ∈ R.loose, R.geometry.corner j = x :=
    R.confined x hxunit hxfree hcand
  rcases hxloose with ⟨j, hj, hjx⟩
  subst hjx
  have hvj : σ (R.geometry.corner j) = R.v := hxv
  -- `j` n'est pas `i` : sinon `v` et `w` seraient égales.
  have hji : j ≠ i := by
    intro h
    subst h
    have hvw : R.v = R.w := (hxv.symm.trans hval).trans hw
    exact R.vw_ne hvw
  -- Les deux coins lâches sont donc `i` et `j`.
  have hloose : R.loose = {i, j} := by
    have hsub : ({i, j} : Finset (Fin 4)) ⊆ R.loose := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have hine : i ∉ ({j} : Finset (Fin 4)) := by simp [Ne.symm hji]
    have hcard : ({i, j} : Finset (Fin 4)).card = R.loose.card := by
      calc
        ({i, j} : Finset (Fin 4)).card = ({j} : Finset (Fin 4)).card + 1 :=
          Finset.card_insert_of_notMem hine
        _ = 2 := by simp
        _ = R.loose.card := R.loose_card.symm
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  -- Les deux valeurs sont parmi les deux valeurs partagées.
  have hwab : w = R.a ∨ w = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hw]
      exact Or.inr h2
    · rw [hw]
      exact Or.inl h2
  have hvab : R.v = R.a ∨ R.v = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- Les quatre coins ne portent que `a` et `b`.
  have hcorner (k : Fin 4) :
      σ (R.geometry.corner k) = R.a ∨ σ (R.geometry.corner k) = R.b := by
    have hmem (k : Fin 4) : R.geometry.corner k ∈ rectangleCorners R.geometry.corner := by
      fin_cases k <;> simp [rectangleCorners]
    have hsplit (k : Fin 4) : k ∈ R.loose ∨ k ∈ R.tight := by
      have hk : k ∈ Finset.univ := Finset.mem_univ k
      rw [← R.cover] at hk
      exact Finset.mem_union.mp hk
    rcases hsplit k with hl | ht
    · rw [hloose] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with h | h
      · have hσi : σ (R.geometry.corner k) = w := by
          rw [h]
          exact hval
        rw [hσi]
        exact hwab
      · rw [h, hvj]
        exact hvab
    · have hcand : State.Candidate scopes st (R.geometry.corner k) (σ (R.geometry.corner k)) :=
        State.candidate_of_compatible hstate (R.free _ (hmem k))
      exact (R.tight_cands k ht _).mp hcand
  have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
    intro x hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcorner 0
    · exact hcorner 1
    · exact hcorner 2
    · exact hcorner 3
  obtain ⟨τ, hτ, hne⟩ :=
    R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
  obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
  exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)

/-- Une élimination du type 4 préserve exactement les solutions compatibles. -/
theorem unique_rectangle_type4_preserves [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType4 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i ∈ R.loose)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type4_elim_justified R hUniq i hi w hw hwcand)

/-! ### Témoin du type 4

Le modèle est un treillis de treize cellules : deux lignes (`{0, 2, 4, 12}` et
`{1, 3, 5}`), deux colonnes (`{0, 1, 8}` et `{2, 3, 9}`), deux blocs (`{0, 2, 6}`
et `{1, 3, 7}`) et des portées auxiliaires (`{4, 6, 8}`, `{4, 10}`, `{4, 11}`,
`{4, 5, 9}`, `{4, 6, 10}`, `{9, 10}`, `{9, 7}`, `{12, 10}`). Les coins sont `0`,
`1`, `2`, `3` : `0` et `2` forment l'arête horizontale supérieure, `1` et `3`
l'arête horizontale inférieure ; les blocs découpent donc le rectangle selon
les lignes.

La ligne des coins lâches `{0, 2, 4, 12}` est une **maison pleine** : quatre
cellules pour quatre valeurs. Les coins `0` et `2` sont les **lâches** (leurs
candidats contiennent `0` et `1`), les coins `1` et `3` sont les **serrés**
(candidats `{0, 1}`) : les indices `5 = 3` et `7 = 2` les serrent. La valeur `0`
n'a d'autre place dans la ligne que les coins `0` et `2` : la case `4` est
serrée sur `{2}` (les indices `10 = 0` et `11 = 1` la ferment) et la case `12`
l'est par la portée `{12, 10}` (l'indice `10 = 0`). Aucune case fixée de la
ligne ne porte `0`. L'élimination porte donc sur `1` dans les coins `0` et `2`.
-/

/-- Les portées du modèle du type 4. -/
def rectangleType4Scopes : Scopes (Fin 13) :=
  {({0, 2, 4, 12} : Finset (Fin 13)), {1, 3, 5}, {0, 1, 8}, {2, 3, 9}, {0, 2, 6},
    {1, 3, 7}, {4, 6, 8}, {4, 10}, {4, 11}, {4, 5, 9}, {4, 6, 10}, {9, 10}, {9, 7},
    {12, 10}}

/-- L'état du témoin : la cellule `5` porte `3`, la cellule `7` porte `2`, la
    cellule `10` porte `0`, la cellule `11` porte `1`. -/
def rectangleType4State : State (Fin 13) (Fin 4) :=
  fun x => if x = 5 then some 3 else if x = 7 then some 2 else if x = 10 then some 0
    else if x = 11 then some 1 else none

/-- Les quatre coins du modèle : `0`, `1`, `2`, `3`. -/
private def rectangleType4Corner (i : Fin 4) : Fin 13 := ⟨i.val, by omega⟩

/-- La géométrie du modèle : les blocs suivent les lignes du rectangle. -/
def rectangleType4Geometry : RectangleGeometry rectangleType4Scopes where
  corner := rectangleType4Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 13 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4, 12} else {1, 3, 5}
  cols := fun i => if i = 0 then {0, 1, 8} else {2, 3, 9}
  blocks := fun i => if i = 0 then {0, 2, 6} else {1, 3, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType4Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des paires par recherche dans le type fini des portées du modèle. -/
local instance rectangleType4PeerDecidable (x y : Fin 13) :
    Decidable (IsPeer rectangleType4Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType4Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des treize cellules du modèle. -/
local instance rectangleType4CandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType4Scopes rectangleType4State x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance rectangleType4CompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType4Scopes rectangleType4State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType4Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType4State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 4 sur le témoin : les coins `0` et `2` sont lâches, les
    coins `1` et `3` serrés, la portée est la ligne `{0, 2, 4, 12}`, la valeur
    confinée est `0` et la valeur éliminée est `1`. -/
def rectangleType4Premises : UniqueRectangleType4 rectangleType4Scopes rectangleType4State where
  geometry := rectangleType4Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType4Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  loose := {0, 2}
  tight := {1, 3}
  loose_card := by decide
  tight_card := by decide
  cover := by decide
  disjoint := by decide
  rowIdx := 0
  loose_row := by decide
  unit := {0, 2, 4, 12}
  unit_mem := by decide
  unit_card := by decide
  loose_mem := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  tight_cands := by
    intro i hi v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> fin_cases v <;> decide
  loose_cands := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  nonvacuous := by decide

/-- L'affectation unique du témoin : les coins portent `0, 1, 3, 0`. -/
def rectangleType4WitnessSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 1 else if x = 7 then 2
    else if x = 8 then 3 else if x = 9 then 1 else if x = 10 then 0 else 1

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem rectangleType4_ne {σ : Solution (Fin 13) (Fin 4)}
    (hσ : State.Compatible rectangleType4Scopes rectangleType4State σ)
    {x y : Fin 13} (hpeer : IsPeer rectangleType4Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Le témoin admet exactement une solution compatible. -/
theorem rectangleType4Witness_unique :
    State.HasUniqueSolution rectangleType4Scopes rectangleType4State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType4WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h5 : σ 5 = 3 := hσ.2 5 3 rfl
  have h7 : σ 7 = 2 := hσ.2 7 2 rfl
  have h10 : σ 10 = 0 := hσ.2 10 0 rfl
  have h11 : σ 11 = 1 := hσ.2 11 1 rfl
  have h4 : σ 4 = 2 := by
    have h4a : σ 4 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h4b : σ 4 ≠ 1 := by rw [← h11]; exact rectangleType4_ne hσ (by decide)
    have h4c : σ 4 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 3 → z = 2) _ h4a h4b h4c
  have h9 : σ 9 = 1 := by
    have h9a : σ 9 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h9b : σ 9 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h9c : σ 9 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h9a h9b h9c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 1 := by rw [← h9]; exact rectangleType4_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h3c : σ 3 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h3a h3b h3c
  have h1 : σ 1 = 1 := by
    have h1a : σ 1 ≠ 0 := by rw [← h3]; exact rectangleType4_ne hσ (by decide)
    have h1b : σ 1 ≠ 2 := by rw [← h7]; exact rectangleType4_ne hσ (by decide)
    have h1c : σ 1 ≠ 3 := by rw [← h5]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h1a h1b h1c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 0 := by rw [← h3]; exact rectangleType4_ne hσ (by decide)
    have h2b : σ 2 ≠ 1 := by rw [← h9]; exact rectangleType4_ne hσ (by decide)
    have h2c : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h2a h2b h2c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 1 := by rw [← h1]; exact rectangleType4_ne hσ (by decide)
    have h0b : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h0c : σ 0 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 1 → z ≠ 2 → z ≠ 3 → z = 0) _ h0a h0b h0c
  have h8 : σ 8 = 3 := by
    have h8a : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType4_ne hσ (by decide)
    have h8b : σ 8 ≠ 1 := by rw [← h1]; exact rectangleType4_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 1 → z ≠ 2 → z = 3) _ h8a h8b h8c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 0 := by rw [← h0]; exact rectangleType4_ne hσ (by decide)
    have h6b : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h6c : σ 6 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h6a h6b h6c
  have h12 : σ 12 = 1 := by
    have h12a : σ 12 ≠ 0 := by rw [← h10]; exact rectangleType4_ne hσ (by decide)
    have h12b : σ 12 ≠ 2 := by rw [← h4]; exact rectangleType4_ne hσ (by decide)
    have h12c : σ 12 ≠ 3 := by rw [← h2]; exact rectangleType4_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 0 → z ≠ 2 → z ≠ 3 → z = 1) _ h12a h12b h12c
  funext i
  fin_cases i <;> simp [rectangleType4WitnessSolution, *]

/-- La cellule `0` porte les quatre candidats avant l'étape. -/
theorem rectangleType4Witness_target (v : Fin 4) :
    State.Candidate rectangleType4Scopes rectangleType4State 0 v ↔
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

/-- Le type 4 justifie l'élimination de `1` en `0` sur le témoin. -/
theorem rectangleType4Witness_fires :
    Justified rectangleType4Scopes (candidateBoard rectangleType4Scopes rectangleType4State)
      (Effect.elim (rectangleType4Corner 0) 1) :=
  unique_rectangle_type4_elim_justified rectangleType4Premises rectangleType4Witness_unique 0
    (by decide) 1 rfl (by decide)

/-- La valeur `1` est candidate en `0` avant l'étape et ne l'est plus après. -/
theorem rectangleType4Witness_mords :
    (candidateBoard rectangleType4Scopes rectangleType4State).cands 0 1 ∧
    ¬ (Effect.apply (candidateBoard rectangleType4Scopes rectangleType4State)
      (Effect.elim 0 1)).cands 0 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType4State 0 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ## Rectangle d'unicité de type 6 (`unique_rectangle` type 6)

Les deux coins **serrés** sont en **diagonale** : les coins `0` et `3`. Les deux
coins **lâches** sont les coins `1` et `2` : `1` est dans la seconde ligne et la
première colonne, `2` dans la première ligne et la seconde colonne.

La valeur `v` (l'une des deux valeurs partagées `a`, `b`) n'a **d'autre place**,
dans les deux lignes et les deux colonnes du rectangle, que les quatre coins. Les
deux lignes et les deux colonnes sont des **maisons pleines** : autant de cases
que de valeurs, donc `v` y est placée.

Sous l'hypothèse d'unicité, la conclusion du code Python est l'élimination de
l'autre valeur `w` des deux coins serrés. La preuve est celle du type 1 : si un
coin serré portait `w`, la valeur `v` serait placée dans sa ligne et dans sa
colonne, donc dans les deux coins lâches ; les quatre coins ne porteraient alors
que `a` et `b`, et l'échange des deux valeurs sur les quatre coins donnerait une
seconde solution compatible. L'unicité serait contredite.

Comme pour le type 4, deux conditions sont nécessaires, et elles sont vérifiées
ici :

- **aucune case fixée** des deux lignes et des deux colonnes ne porte `v` : la
  valeur y serait déjà placée, l'argument d'échange ne vaudrait plus ;
- la valeur `v` est **confinée aux coins** dans les deux lignes et les deux
  colonnes : sans cette condition, `v` pourrait se placer ailleurs, et les coins
  lâches ne seraient pas forcés à la porter.

L'énoncé est **plus faible** que la règle Python : il ne suppose pas que les
coins `1` et `2` soient lâches au sens strict du code (candidats autres que
`{a, b}`). L'argument ne s'en sert pas.
-/

/-- La prémisse du rectangle d'unicité de type 6 : deux coins serrés **en
    diagonale** (`0` et `3`), et une valeur `v` dont la seule place possible,
    dans les deux lignes et les deux colonnes du rectangle, est un coin. -/
structure UniqueRectangleType6 [DecidableEq ι] [Fintype ι] [Fintype V] [DecidableEq V]
    (scopes : Scopes ι) (st : State ι V) where
  /-- Le rectangle à deux blocs. -/
  geometry : RectangleGeometry scopes
  /-- La première valeur partagée. -/
  a : V
  /-- La seconde valeur partagée. -/
  b : V
  /-- Les deux valeurs partagées sont distinctes. -/
  ab_ne : a ≠ b
  /-- La valeur confinée aux coins. -/
  v : V
  /-- La valeur éliminée des coins serrés. -/
  w : V
  /-- Les deux valeurs sont distinctes. -/
  vw_ne : v ≠ w
  /-- Les deux valeurs sont les deux valeurs partagées. -/
  vw_pair : (v = a ∧ w = b) ∨ (v = b ∧ w = a)
  /-- Aucun coin ne porte de valeur fixée. -/
  free : ∀ x ∈ rectangleCorners geometry.corner, st x = none
  /-- Le coin serré `0` porte exactement `{a, b}`. -/
  tight0 : ∀ val, State.Candidate scopes st (geometry.corner 0) val ↔ val = a ∨ val = b
  /-- Le coin serré `3` porte exactement `{a, b}`. -/
  tight3 : ∀ val, State.Candidate scopes st (geometry.corner 3) val ↔ val = a ∨ val = b
  /-- Les coins de la première ligne sont les coins `0` et `2`. -/
  row0_corners :
    geometry.rows 0 ∩ rectangleCorners geometry.corner = {geometry.corner 0, geometry.corner 2}
  /-- Les coins de la seconde ligne sont les coins `1` et `3`. -/
  row1_corners :
    geometry.rows 1 ∩ rectangleCorners geometry.corner = {geometry.corner 1, geometry.corner 3}
  /-- Les coins de la première colonne sont les coins `0` et `1`. -/
  col0_corners :
    geometry.cols 0 ∩ rectangleCorners geometry.corner = {geometry.corner 0, geometry.corner 1}
  /-- Les coins de la seconde colonne sont les coins `2` et `3`. -/
  col1_corners :
    geometry.cols 1 ∩ rectangleCorners geometry.corner = {geometry.corner 2, geometry.corner 3}
  /-- Les deux lignes sont des portées de la grille. -/
  rows_mem : ∀ i, geometry.rows i ∈ scopes
  /-- Les deux colonnes sont des portées de la grille. -/
  cols_mem : ∀ i, geometry.cols i ∈ scopes
  /-- Les deux lignes sont des maisons pleines. -/
  rows_full : ∀ i, (geometry.rows i).card = Fintype.card V
  /-- Les deux colonnes sont des maisons pleines. -/
  cols_full : ∀ i, (geometry.cols i).card = Fintype.card V
  /-- La portée des deux lignes et des deux colonnes. -/
  house : Finset ι
  /-- Les deux lignes sont dans la portée. -/
  house_rows : ∀ i, geometry.rows i ⊆ house
  /-- Les deux colonnes sont dans la portée. -/
  house_cols : ∀ i, geometry.cols i ⊆ house
  /-- La valeur `v` n'a d'autre place, dans les deux lignes et les deux colonnes,
      que les quatre coins. -/
  confined : ∀ x ∈ house, st x = none → State.Candidate scopes st x v →
    x ∈ rectangleCorners geometry.corner
  /-- Aucune case fixée des deux lignes et des deux colonnes ne porte `v`. -/
  no_fixed : ∀ x ∈ house, st x ≠ some v

/-- **Type 6.** Sous l'hypothèse d'unicité, la valeur `w` ne peut pas être portée
    par l'un des deux coins serrés : elle y est éliminée. -/
theorem unique_rectangle_type6_elim_justified [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType6 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i = 0 ∨ i = 3)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Justified scopes (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w) := by
  apply Justified.elim
  intro σ hσ hval
  have hstate : State.Compatible scopes st σ := hσ.1
  -- Les deux valeurs sont parmi les deux valeurs partagées.
  have hwab : w = R.a ∨ w = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hw]
      exact Or.inr h2
    · rw [hw]
      exact Or.inl h2
  have hvab : R.v = R.a ∨ R.v = R.b := by
    rcases R.vw_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
  -- La valeur `v` est présente dans chacune des deux lignes et des deux colonnes.
  have hpres_rows (j : Fin 2) : PresentIn σ (R.geometry.rows j) R.v :=
    full_house_present σ (R.geometry.rows j) R.v (R.rows_full j)
      (hstate.1 (R.geometry.rows j) (R.rows_mem j))
  have hpres_cols (j : Fin 2) : PresentIn σ (R.geometry.cols j) R.v :=
    full_house_present σ (R.geometry.cols j) R.v (R.cols_full j)
      (hstate.1 (R.geometry.cols j) (R.cols_mem j))
  -- La case qui porte `v` dans une maison est vide, porte `v` en candidat, et
  -- est donc un coin.
  have hcorner_of {s : Finset ι} (hshouse : s ⊆ R.house)
      (x : ι) (hxs : x ∈ s) (hxv : σ x = R.v) :
      x ∈ rectangleCorners R.geometry.corner := by
    have hxhouse : x ∈ R.house := hshouse hxs
    have hxfree : st x = none := by
      by_cases hx : st x = none
      · exact hx
      · exfalso
        have hsome : st x = some R.v := by
          cases hx' : st x with
          | none => exact absurd hx' hx
          | some w' =>
            have hw' : w' = R.v := (hstate.2 x w' hx').symm.trans hxv
            exact congrArg some hw'
        exact R.no_fixed x hxhouse hsome
    have hcand : State.Candidate scopes st x R.v := by
      rw [hxv.symm]
      exact State.candidate_of_compatible hstate hxfree
    exact R.confined x hxhouse hxfree hcand
  -- Chaque coin appartient aux quatre coins du rectangle.
  have hmem (k : Fin 4) : R.geometry.corner k ∈ rectangleCorners R.geometry.corner := by
    fin_cases k <;> simp [rectangleCorners]
  rcases hi with rfl | rfl
  · -- Le coin `0` porte `w` : contradiction.
    have h0w : σ (R.geometry.corner 0) = w := hval
    -- `v` est placée dans la première ligne, en un coin : le coin `2`.
    rcases hpres_rows 0 with ⟨x, hxs, hxv⟩
    have hxc : x ∈ rectangleCorners R.geometry.corner :=
      hcorner_of (R.house_rows 0) x hxs hxv
    have hxedge : x = R.geometry.corner 0 ∨ x = R.geometry.corner 2 := by
      have hmemx : x ∈ R.geometry.rows 0 ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hxs, hxc⟩
      rw [R.row0_corners] at hmemx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemx
      exact hmemx
    rcases hxedge with hx0 | hx2
    · subst hx0
      exact R.vw_ne ((h0w.symm.trans hxv).symm.trans hw)
    · subst hx2
      have h2v : σ (R.geometry.corner 2) = R.v := hxv
      -- `v` est placée dans la première colonne, en un coin : le coin `1`.
      rcases hpres_cols 0 with ⟨y, hys, hyv⟩
      have hyc : y ∈ rectangleCorners R.geometry.corner :=
        hcorner_of (R.house_cols 0) y hys hyv
      have hyedge : y = R.geometry.corner 0 ∨ y = R.geometry.corner 1 := by
        have hmemy : y ∈ R.geometry.cols 0 ∩ rectangleCorners R.geometry.corner :=
          Finset.mem_inter.mpr ⟨hys, hyc⟩
        rw [R.col0_corners] at hmemy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemy
        exact hmemy
      rcases hyedge with hy0 | hy1
      · subst hy0
        exact R.vw_ne ((h0w.symm.trans hyv).symm.trans hw)
      · subst hy1
        have h1v : σ (R.geometry.corner 1) = R.v := hyv
        -- Les quatre coins ne portent que `a` et `b`.
        have hcand3 :
            State.Candidate scopes st (R.geometry.corner 3) (σ (R.geometry.corner 3)) :=
          State.candidate_of_compatible hstate (R.free _ (hmem 3))
        have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
          intro x hx
          simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · rw [h0w]
            exact hwab
          · rw [h1v]
            exact hvab
          · rw [h2v]
            exact hvab
          · exact (R.tight3 _).mp hcand3
        obtain ⟨τ, hτ, hne⟩ :=
          R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
        obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
        exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)
  · -- Le coin `3` porte `w` : contradiction.
    have h3w : σ (R.geometry.corner 3) = w := hval
    -- `v` est placée dans la seconde ligne, en un coin : le coin `1`.
    rcases hpres_rows 1 with ⟨x, hxs, hxv⟩
    have hxc : x ∈ rectangleCorners R.geometry.corner :=
      hcorner_of (R.house_rows 1) x hxs hxv
    have hxedge : x = R.geometry.corner 1 ∨ x = R.geometry.corner 3 := by
      have hmemx : x ∈ R.geometry.rows 1 ∩ rectangleCorners R.geometry.corner :=
        Finset.mem_inter.mpr ⟨hxs, hxc⟩
      rw [R.row1_corners] at hmemx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmemx
      exact hmemx
    rcases hxedge with hx1 | hx3
    · subst hx1
      have h1v : σ (R.geometry.corner 1) = R.v := hxv
      -- `v` est placée dans la seconde colonne, en un coin : le coin `2`.
      rcases hpres_cols 1 with ⟨y, hys, hyv⟩
      have hyc : y ∈ rectangleCorners R.geometry.corner :=
        hcorner_of (R.house_cols 1) y hys hyv
      have hyedge : y = R.geometry.corner 2 ∨ y = R.geometry.corner 3 := by
        have hmemy : y ∈ R.geometry.cols 1 ∩ rectangleCorners R.geometry.corner :=
          Finset.mem_inter.mpr ⟨hys, hyc⟩
        rw [R.col1_corners] at hmemy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemy
        exact hmemy
      rcases hyedge with hy2 | hy3
      · subst hy2
        have h2v : σ (R.geometry.corner 2) = R.v := hyv
        -- Les quatre coins ne portent que `a` et `b`.
        have hcand0 :
            State.Candidate scopes st (R.geometry.corner 0) (σ (R.geometry.corner 0)) :=
          State.candidate_of_compatible hstate (R.free _ (hmem 0))
        have hvals : ∀ x ∈ rectangleCorners R.geometry.corner, σ x = R.a ∨ σ x = R.b := by
          intro x hx
          simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact (R.tight0 _).mp hcand0
          · rw [h1v]
            exact hvab
          · rw [h2v]
            exact hvab
          · rw [h3w]
            exact hwab
        obtain ⟨τ, hτ, hne⟩ :=
          R.geometry.exists_swapped R.a R.b R.ab_ne σ hstate (fun _ _ h => h) R.free hvals
        obtain ⟨σ₀, _, huniq⟩ := State.hasUniqueSolution_iff.mp hUniq
        exact hne ((huniq τ hτ).trans (huniq σ hstate).symm)
      · subst hy3
        exact R.vw_ne ((h3w.symm.trans hyv).symm.trans hw)
    · subst hx3
      exact R.vw_ne ((h3w.symm.trans hxv).symm.trans hw)

/-- Une élimination du type 6 préserve exactement les solutions compatibles. -/
theorem unique_rectangle_type6_preserves [DecidableEq ι] [Fintype ι]
    [DecidableEq V] [Fintype V]
    {scopes : Scopes ι} {st : State ι V} (R : UniqueRectangleType6 scopes st)
    (hUniq : State.HasUniqueSolution scopes st) (i : Fin 4) (hi : i = 0 ∨ i = 3)
    (w : V) (hw : w = R.w)
    (hwcand : State.Candidate scopes st (R.geometry.corner i) w) :
    Board.CompatibleSolutions scopes (Effect.apply (candidateBoard scopes st) (Effect.elim (R.geometry.corner i) w))
      = Board.CompatibleSolutions scopes (candidateBoard scopes st) :=
  justified_preserves (unique_rectangle_type6_elim_justified R hUniq i hi w hw hwcand)

/-! ### Témoin du type 6

Le modèle est un treillis de treize cellules : deux lignes (`{0, 2, 4, 5}` et
`{1, 3, 6, 7}`), deux colonnes (`{0, 1, 8, 9}` et `{2, 3, 10, 11}`), deux blocs
(`{0, 2, 4, 6}` et `{1, 3, 5, 7}`) et des portées auxiliaires (`{12, 5}`,
`{12, 6}`, `{12, 8}`, `{12, 11}`). Les coins sont `0`, `1`, `2`, `3` : `0` et
`2` forment l'arête horizontale supérieure, `1` et `3` l'arête horizontale
inférieure ; les blocs découpent donc le rectangle selon les lignes.

Les coins **serrés** sont `0` et `3` — **en diagonale** : `0` est dans la
première ligne et la première colonne, `3` dans la seconde ligne et la seconde
colonne. Les coins **lâches** sont `1` et `2` : `1` est dans la seconde ligne
et la première colonne, `2` dans la première ligne et la seconde colonne.

Les deux lignes et les deux colonnes sont des **maisons pleines** (quatre
cellules pour quatre valeurs). L'état fixe les cellules `4 = 2`, `7 = 3`,
`9 = 3`, `10 = 2` et `12 = 0` ; les quatre coins sont vides. Les candidats des
coins `0` et `3` sont exactement `{0, 1}` ; ceux des coins `1` et `2` sont
`{0, 1, 2}` et `{0, 1, 3}` — ils sont lâches.

La valeur `0` n'a d'autre place, dans les deux lignes et les deux colonnes,
que les coins : les cases `5`, `6`, `8` et `11` sont vides mais ne portent pas
`0` en candidat, la case `12` étant fixée à `0` et paire avec elles. Aucune
case fixée des deux lignes et des deux colonnes ne porte `0`.

L'affectation unique du témoin est `0, 2, 3, 0, 2, 1, 1, 3, 1, 3, 2, 1, 0` : les
deux coins serrés portent bien `0`, la valeur confinée.
-/

/-- Les portées du modèle du type 6. -/
def rectangleType6Scopes : Scopes (Fin 13) :=
  {({0, 2, 4, 5} : Finset (Fin 13)), {1, 3, 6, 7}, {0, 1, 8, 9}, {2, 3, 10, 11},
    {0, 2, 4, 6}, {1, 3, 5, 7}, {12, 5}, {12, 6}, {12, 8}, {12, 11}}

/-- L'état du témoin : les cellules `4` et `10` portent `2`, les cellules `7`
    et `9` portent `3`, la cellule `12` porte `0`. -/
def rectangleType6State : State (Fin 13) (Fin 4) :=
  fun x => if x = 4 then some 2 else if x = 7 then some 3 else if x = 9 then some 3
    else if x = 10 then some 2 else if x = 12 then some 0 else none

/-- Les quatre coins du modèle : `0`, `1`, `2`, `3`. -/
private def rectangleType6Corner (i : Fin 4) : Fin 13 := ⟨i.val, by omega⟩

/-- La géométrie du modèle : les blocs suivent les lignes du rectangle. -/
def rectangleType6Geometry : RectangleGeometry rectangleType6Scopes where
  corner := rectangleType6Corner
  corner_inj := by
    intro i j h
    exact Fin.ext (congrArg (fun c : Fin 13 => c.val) h)
  rows := fun i => if i = 0 then {0, 2, 4, 5} else {1, 3, 6, 7}
  cols := fun i => if i = 0 then {0, 1, 8, 9} else {2, 3, 10, 11}
  blocks := fun i => if i = 0 then {0, 2, 4, 6} else {1, 3, 5, 7}
  houses_mem := by intro i; fin_cases i <;> decide
  row_cut := by intro i; fin_cases i <;> decide
  col_cut := by intro i; fin_cases i <;> decide
  block_cut := Or.inl (by intro i; fin_cases i <;> decide)
  scope_cut := by
    intro s hs
    simp only [rectangleType6Scopes, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inr (Or.inr ⟨0, by decide⟩)
    · exact Or.inr (Or.inr ⟨1, by decide⟩)
    · exact Or.inr (Or.inl ⟨0, by decide⟩)
    · exact Or.inr (Or.inl ⟨1, by decide⟩)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)

/-- Décision des paires par recherche dans le type fini des portées du modèle. -/
local instance rectangleType6PeerDecidable (x y : Fin 13) :
    Decidable (IsPeer rectangleType6Scopes x y) :=
  decidable_of_iff (x ≠ y ∧ ∃ s : ↥rectangleType6Scopes, x ∈ s.val ∧ y ∈ s.val) (by
    constructor
    · rintro ⟨hne, s, hx, hy⟩
      exact ⟨hne, s.val, s.property, hx, hy⟩
    · rintro ⟨hne, s, hs, hx, hy⟩
      exact ⟨hne, ⟨s, hs⟩, hx, hy⟩)

/-- Décision des candidats par parcours des treize cellules du modèle. -/
local instance rectangleType6CandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType6Scopes rectangleType6State x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité d'une affectation donnée, sans énumérer les solutions. -/
local instance rectangleType6CompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType6Scopes rectangleType6State σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType6Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType6State x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 6 sur le témoin : les coins `0` et `3` sont serrés et
    en diagonale, la valeur confinée est `0` et la valeur éliminée est `1`. -/
def rectangleType6Premises : UniqueRectangleType6 rectangleType6Scopes rectangleType6State where
  geometry := rectangleType6Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType6Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight0 := by
    intro val
    fin_cases val <;> decide
  tight3 := by
    intro val
    fin_cases val <;> decide
  row0_corners := by decide
  row1_corners := by decide
  col0_corners := by decide
  col1_corners := by decide
  rows_mem := by intro i; fin_cases i <;> decide
  cols_mem := by intro i; fin_cases i <;> decide
  rows_full := by intro i; fin_cases i <;> decide
  cols_full := by intro i; fin_cases i <;> decide
  house := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
  house_rows := by intro i; fin_cases i <;> decide
  house_cols := by intro i; fin_cases i <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- L'affectation unique du témoin : les coins serrés portent la valeur confinée. -/
def rectangleType6WitnessSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 1 else if x = 6 then 1 else if x = 7 then 3
    else if x = 8 then 1 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 1
    else 0

/-- Deux paires du modèle portent des valeurs différentes dans une solution. -/
private theorem rectangleType6_ne {σ : Solution (Fin 13) (Fin 4)}
    (hσ : State.Compatible rectangleType6Scopes rectangleType6State σ)
    {x y : Fin 13} (hpeer : IsPeer rectangleType6Scopes x y) : σ x ≠ σ y := by
  obtain ⟨hne, s, hs, hx, hy⟩ := hpeer
  exact fun h => hne (hσ.1 s hs hx hy h)

/-- Le témoin admet exactement une solution compatible. -/
theorem rectangleType6Witness_unique :
    State.HasUniqueSolution rectangleType6Scopes rectangleType6State := by
  apply State.hasUniqueSolution_iff.mpr
  refine ⟨rectangleType6WitnessSolution, by decide, ?_⟩
  intro σ hσ
  have h4 : σ 4 = 2 := hσ.2 4 2 rfl
  have h7 : σ 7 = 3 := hσ.2 7 3 rfl
  have h9 : σ 9 = 3 := hσ.2 9 3 rfl
  have h10 : σ 10 = 2 := hσ.2 10 2 rfl
  have h12 : σ 12 = 0 := hσ.2 12 0 rfl
  have h5 : σ 5 = 1 := by
    have h5a : σ 5 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h5b : σ 5 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h5c : σ 5 ≠ 0 := by rw [← h12]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h5a h5b h5c
  have h6 : σ 6 = 1 := by
    have h6a : σ 6 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h6b : σ 6 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h6c : σ 6 ≠ 0 := by rw [← h12]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h6a h6b h6c
  have h0 : σ 0 = 0 := by
    have h0a : σ 0 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h0b : σ 0 ≠ 3 := by rw [← h9]; exact rectangleType6_ne hσ (by decide)
    have h0c : σ 0 ≠ 1 := by rw [← h5]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 1 → z = 0) _ h0a h0b h0c
  have h3 : σ 3 = 0 := by
    have h3a : σ 3 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h3b : σ 3 ≠ 2 := by rw [← h10]; exact rectangleType6_ne hσ (by decide)
    have h3c : σ 3 ≠ 1 := by rw [← h6]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 2 → z ≠ 1 → z = 0) _ h3a h3b h3c
  have h2 : σ 2 = 3 := by
    have h2a : σ 2 ≠ 2 := by rw [← h4]; exact rectangleType6_ne hσ (by decide)
    have h2b : σ 2 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h2c : σ 2 ≠ 1 := by rw [← h5]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 0 → z ≠ 1 → z = 3) _ h2a h2b h2c
  have h1 : σ 1 = 2 := by
    have h1a : σ 1 ≠ 3 := by rw [← h7]; exact rectangleType6_ne hσ (by decide)
    have h1b : σ 1 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h1c : σ 1 ≠ 1 := by rw [← h6]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 0 → z ≠ 1 → z = 2) _ h1a h1b h1c
  have h8 : σ 8 = 1 := by
    have h8a : σ 8 ≠ 3 := by rw [← h9]; exact rectangleType6_ne hσ (by decide)
    have h8b : σ 8 ≠ 0 := by rw [← h0]; exact rectangleType6_ne hσ (by decide)
    have h8c : σ 8 ≠ 2 := by rw [← h1]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 3 → z ≠ 0 → z ≠ 2 → z = 1) _ h8a h8b h8c
  have h11 : σ 11 = 1 := by
    have h11a : σ 11 ≠ 2 := by rw [← h10]; exact rectangleType6_ne hσ (by decide)
    have h11b : σ 11 ≠ 3 := by rw [← h2]; exact rectangleType6_ne hσ (by decide)
    have h11c : σ 11 ≠ 0 := by rw [← h3]; exact rectangleType6_ne hσ (by decide)
    exact (by decide : ∀ z : Fin 4, z ≠ 2 → z ≠ 3 → z ≠ 0 → z = 1) _ h11a h11b h11c
  funext i
  fin_cases i <;> simp [rectangleType6WitnessSolution, *]

/-- La cellule `0` porte les deux candidats `{0, 1}` avant l'étape. -/
theorem rectangleType6Witness_target (v : Fin 4) :
    State.Candidate rectangleType6Scopes rectangleType6State 0 v ↔
      v = 0 ∨ v = 1 := by
  fin_cases v <;> decide

/-- Le type 6 justifie l'élimination de `1` en `0` sur le témoin. -/
theorem rectangleType6Witness_fires :
    Justified rectangleType6Scopes (candidateBoard rectangleType6Scopes rectangleType6State)
      (Effect.elim 0 1) :=
  unique_rectangle_type6_elim_justified rectangleType6Premises rectangleType6Witness_unique 0
    (by decide) 1 rfl (by decide)

/-- La valeur `1` est candidate en `0` avant l'étape et ne l'est plus après. -/
theorem rectangleType6Witness_mords :
    (candidateBoard rectangleType6Scopes rectangleType6State).cands 0 1 ∧
    ¬ (Effect.apply (candidateBoard rectangleType6Scopes rectangleType6State)
      (Effect.elim 0 1)).cands 0 1 := by
  refine ⟨?_, ?_⟩
  · have hfree : rectangleType6State 0 = none := by decide
    rw [candidateBoard_cands_free _ _ _ _ hfree]
    decide
  · simp [Effect.apply_elim]

/-! ### Contre-exemple du type 6

Les mêmes prémisses, mais **sans unicité** : l'état fixe les cellules `4 = 2`,
`5 = 3`, `6 = 3`, `7 = 2`, `9 = 3`, `10 = 2` et `12 = 0`. Les quatre coins sont
vides et ne portent que `{0, 1}` en candidats ; la valeur `0` reste confinée aux
coins dans les deux lignes et les deux colonnes. Les prémisses du type 6
tiennent donc toujours.

Mais la grille a **plusieurs solutions** : les quatre coins ne portent que
`{0, 1}`, et l'échange des deux valeurs sur les quatre coins donne une seconde
solution compatible. L'élimination de `1` en `0` n'est donc pas `Justified`.

Le contre-exemple est **dégénéré** : les coins lâches y sont serrés aussi. C'est
précisément ce qui rend l'argument d'échange indispensable — sur une forme
fidèle (coins lâches strictement plus larges que `{a, b}`), les prémisses
interdisent déjà la configuration mortelle.
-/

/-- L'état du contre-exemple du type 6. -/
def rectangleType6CounterState : State (Fin 13) (Fin 4) :=
  fun x => if x = 4 then some 2 else if x = 5 then some 3 else if x = 6 then some 3
    else if x = 7 then some 2 else if x = 9 then some 3 else if x = 10 then some 2
    else if x = 12 then some 0 else none

/-- Décision des candidats sur l'état du contre-exemple. -/
local instance rectangleType6CounterCandidateDecidable (x : Fin 13) (v : Fin 4) :
    Decidable (State.Candidate rectangleType6Scopes rectangleType6CounterState x v) := by
  unfold State.Candidate
  infer_instance

/-- Décision de la compatibilité sur l'état du contre-exemple. -/
local instance rectangleType6CounterCompatibleDecidable (σ : Solution (Fin 13) (Fin 4)) :
    Decidable (State.Compatible rectangleType6Scopes rectangleType6CounterState σ) :=
  decidable_of_iff
    ((∀ s : ↥rectangleType6Scopes, ∀ x y : Fin 13,
        x ∈ s.val → y ∈ s.val → σ x = σ y → x = y) ∧
      (∀ x v, rectangleType6CounterState x = some v → σ x = v)) (by
    constructor
    · rintro ⟨h, hagree⟩
      exact ⟨fun s hs _ _ hx hy he => h ⟨s, hs⟩ _ _ hx hy he, hagree⟩
    · rintro ⟨h, hagree⟩
      exact ⟨fun s _ _ hx hy he => h s.val s.property hx hy he, hagree⟩)

/-- Les prémisses du type 6 sur le contre-exemple : elles tiennent sans unicité. -/
def rectangleType6CounterPremises :
    UniqueRectangleType6 rectangleType6Scopes rectangleType6CounterState where
  geometry := rectangleType6Geometry
  a := 0
  b := 1
  ab_ne := by decide
  v := 0
  w := 1
  vw_ne := by decide
  vw_pair := by decide
  free := by
    intro x hx
    change x ∈ rectangleCorners rectangleType6Corner at hx
    simp only [rectangleCorners, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  tight0 := by
    intro val
    fin_cases val <;> decide
  tight3 := by
    intro val
    fin_cases val <;> decide
  row0_corners := by decide
  row1_corners := by decide
  col0_corners := by decide
  col1_corners := by decide
  rows_mem := by intro i; fin_cases i <;> decide
  cols_mem := by intro i; fin_cases i <;> decide
  rows_full := by intro i; fin_cases i <;> decide
  cols_full := by intro i; fin_cases i <;> decide
  house := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}
  house_rows := by intro i; fin_cases i <;> decide
  house_cols := by intro i; fin_cases i <;> decide
  confined := by
    intro x hx hfree hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact by decide
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hfree (by decide)
    · exact absurd hv (by decide)
  no_fixed := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- Première solution du contre-exemple : le coin `0` porte la valeur visée `1`. -/
def rectangleType6DeadlySolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 0 else if x = 3 then 1
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 3
    else 0

/-- Seconde solution du contre-exemple : le coin `0` porte `0`. -/
def rectangleType6OtherSolution : Solution (Fin 13) (Fin 4) :=
  fun x => if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 1 else if x = 3 then 0
    else if x = 4 then 2 else if x = 5 then 3 else if x = 6 then 3 else if x = 7 then 2
    else if x = 8 then 2 else if x = 9 then 3 else if x = 10 then 2 else if x = 11 then 3
    else 0

/-- Les deux solutions du contre-exemple sont distinctes. -/
theorem rectangleType6_two_solutions :
    rectangleType6DeadlySolution ≠ rectangleType6OtherSolution := by
  intro h
  have he : (1 : Fin 4) = 0 := congrArg (fun σ : Solution (Fin 13) (Fin 4) => σ 0) h
  exact absurd he (by decide)

/-- Sans unicité, la solution qui porte la valeur visée réfute l'élimination. -/
theorem rectangleType6Counter_not_justified :
    ¬ Justified rectangleType6Scopes
        (candidateBoard rectangleType6Scopes rectangleType6CounterState)
      (Effect.elim 0 1) := by
  intro h
  cases h with
  | elim hf =>
    have hσ : State.Compatible rectangleType6Scopes rectangleType6CounterState
        rectangleType6DeadlySolution := by decide
    exact hf rectangleType6DeadlySolution
      ((compatible_candidateBoard_iff _ _ _).mpr hσ) rfl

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