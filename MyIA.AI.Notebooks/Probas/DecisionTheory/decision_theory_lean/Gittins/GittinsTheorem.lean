import Gittins.Basic
import Gittins.Discount

/-!
# Théorème de l'indice de Gittins — faits structurels et optimalité

Ce fichier formalise l'indice de Gittins pour les bandits manchots à actualisation
géométrique, divisé en deux couches :

* **Faits structurels (modèle à moyenne connue).** `BanditArm` ne porte
  que la moyenne réelle — pas de distribution a posteriori — le modèle représenté
  est donc le régime *à bras connus*. Là, l'indice de Gittins égale la moyenne
  réelle (la valeur de retraite rendant indifférentes les actions jouer vs.
  retirer sous actualisation géométrique) : `gittins_index_known_arm` tient
  définitionnellement et `gittins_index_monotone_discount` tient parce que
  l'indice est indépendant de `γ` pour un bras connu — la dépendance classique
  en `γ` vit dans le terme d'*exploration*, absent ici (voir `discount_monotone`
  dans `Discount.lean` pour la dépendance en `γ` de la valeur actualisée du côté
  `ℝ`).

* **Optimalité (prouvée, modèle à moyenne connue).** `gittins_optimality` est
  prouvé pour le régime que le type représente : `discountedValue` est une somme
  actualisée sans espérance, et la politique de l'indice choisit à chaque pas un
  bras de moyenne maximale (`policyMeanAt_gittins`). Chaque terme de la série de
  toute autre politique est alors borné par `γⁿ · bestMean` (`policyMeanAt_le`),
  et `tsum_mono` conclut. La version générale pour des bras *incertains* (terme
  d'exploration, arrêt optimal, Bellman) reste hors de ce lac : aucun énoncé ne
  la promet ici.
-/

namespace Gittins

/-!
## Définition de l'indice de Gittins

L'indice de Gittins d'un bras est le supremum des « valeurs de retraite »
telles que continuer à jouer le bras vaut mieux que retirer à cette valeur.
-/

/-- L'indice de Gittins d'un bras de bandit.

    Dans le **modèle à moyenne connue** que représente `BanditArm` (un bras ne
    portant que sa moyenne réelle — pas d'incertitude a posteriori), l'indice de
    Gittins égale la moyenne réelle. C'est la valeur de retraite `λ` à laquelle
    jouer le bras indéfiniment (`μ · Σ γⁿ = μ / (1 - γ)`, voir
    `present_value_constant` dans `Discount.lean`) est indifférent à retirer à
    `λ` (`λ / (1 - γ)`), i.e. `λ = μ`.

    La dépendance en `γ` et la non-trivialité de l'indice de Gittins classique
    vivent entièrement dans le terme d'*exploration*, qui requiert un posterior
    incertain (par ex. Beta–Bernoulli) et la machinerie arrêt optimal / Bellman
    absente de Mathlib. Ce terme est absent ici ; `gittins_optimality` ci-dessous
    est prouvé pour le modèle à moyenne connue. -/
def gittinsIndex (arm : BanditArm) (γ : ℝ) (history : RewardHistory) : ℝ :=
  arm.trueMean

/-!
## Théorème d'optimalité

La politique de l'indice de Gittins (jouer le bras d'indice de Gittins le plus
élevé) est optimale pour le bandit manchot multi-bras actualisé à horizon infini,
dans le régime à moyennes connues que ce lac formalise.
-/

/-- Une politique d'indice de Gittins : à chaque pas, jouer le bras d'indice de Gittins le plus élevé. -/
noncomputable def gittinsPolicy (inst : BanditInstance) (histories : Array RewardHistory) : Nat :=
  -- Argmax de l'indice de Gittins sur les bras (dans le modèle à moyenne connue,
  -- c'est le bras de `trueMean` le plus élevé, i.e. le bras glouton — correct
  -- pour les bras connus).
  ((Array.range inst.arms.size).foldl
    (fun (best : Nat × ℝ) i =>
      match inst.arms[i]? with
      | none => best
      | some arm =>
        let g := gittinsIndex arm inst.discount (histories[i]?.getD [])
        if g > best.2 then (i, g) else best)
    (0, 0)).1

/-- La récompense moyenne du bras que la politique `π` joue au pas `n`, et `0`
    quand cet indice ne désigne aucun bras de l'instance.

    C'est la seule récompense que ce modèle puisse nommer : `BanditArm` ne porte
    que `trueMean`, il n'y a ici ni distribution à échantillonner ni espérance à
    prendre. -/
noncomputable def policyMeanAt (inst : BanditInstance) (π : Policy) (n : ℕ) : ℝ :=
  match inst.arms[π n]? with
  | some arm => arm.trueMean
  | none => 0

/-- **Valeur actualisée d'une politique** dans le modèle à moyennes connues :
    `V π = Σₙ γⁿ · μ(π n)`.

    C'est un `tsum` de `ℝ` et **non une espérance** : le régime que `BanditArm`
    représente est celui des bras à moyennes connues, où la récompense de chaque
    pas vaut sa moyenne réelle, sans aléa. Y écrire un `E[…]` mentirait sur ce que
    le type porte ; la version probabiliste (posterior Beta–Bernoulli, terme
    d'exploration) est hors de ce lac — ce n'est pas cette définition, et c'est
    précisément pourquoi l'énoncé ci-dessous est restreint à ce régime au lieu de
    promettre le théorème général.

    Sous `0 < γ < 1` et des moyennes bornées, la série converge ;
    `present_value_constant` en est le cas d'une récompense constante. -/
noncomputable def discountedValue (inst : BanditInstance) (π : Policy) : ℝ :=
  ∑' n : ℕ, inst.discount ^ n * policyMeanAt inst π n

/-!
## Lemmes d'appui de la preuve d'optimalité

La politique de l'indice choisit un bras de moyenne maximale à chaque pas. Ces
définitions et lemmes nomment ce maximum (`bestMean`) et établissent que le pli
argmax de `gittinsPolicy` l'atteint.
-/

/-- Moyenne lue par indice : celle du bras désigné, `0` si l'indice ne désigne aucun bras. -/
noncomputable def meanOpt (inst : BanditInstance) (i : Nat) : ℝ :=
  (inst.arms[i]?).map BanditArm.trueMean |>.getD 0

/-- Maximum des moyennes, plancher `0`. -/
noncomputable def bestMean (inst : BanditInstance) : ℝ :=
  (List.range inst.arms.size).foldr (fun i acc => max (meanOpt inst i) acc) 0

/-- Un pas du pli argmax de `gittinsPolicy`. -/
noncomputable def gstep (inst : BanditInstance) (best : Nat × ℝ) (i : Nat) : Nat × ℝ :=
  match inst.arms[i]? with
  | none => best
  | some arm =>
    if gittinsIndex arm inst.discount [] > best.2 then (i, gittinsIndex arm inst.discount [])
    else best

theorem policyMeanAt_eq (inst : BanditInstance) (π : Policy) (n : ℕ) :
    policyMeanAt inst π n = meanOpt inst (π n) := by
  cases h : inst.arms[π n]? with
  | none => simp only [policyMeanAt, meanOpt, h]; rfl
  | some arm => simp only [policyMeanAt, meanOpt, h]; rfl

theorem meanOpt_eq_of_get {inst : BanditInstance} {i : Nat} {arm : BanditArm}
    (h : inst.arms[i]? = some arm) : meanOpt inst i = arm.trueMean := by
  simp [meanOpt, h]

theorem meanOpt_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (i : Nat) : 0 ≤ meanOpt inst i := by
  cases h : inst.arms[i]? with
  | none => simp [meanOpt, h]
  | some arm =>
    rw [meanOpt_eq_of_get h]
    exact hmean arm (Array.mem_of_getElem? h)

theorem bestMean_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) : 0 ≤ bestMean inst := by
  show 0 ≤ (List.range inst.arms.size).foldr (fun i acc => max (meanOpt inst i) acc) 0
  induction (List.range inst.arms.size) with
  | nil => exact le_refl 0
  | cons i l ih => exact le_sup_of_le_right ih

theorem le_foldr_of_mem {inst : BanditInstance} {l : List Nat} {i : Nat} (hi : i ∈ l) :
    meanOpt inst i ≤ l.foldr (fun j acc => max (meanOpt inst j) acc) 0 := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst h
      exact le_sup_left
    · exact le_trans (ih h) le_sup_right

/-- Tout indice reste sous le maximum des moyennes (hors des bras, la moyenne lue vaut `0`). -/
theorem meanOpt_le_best (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (k : Nat) :
    meanOpt inst k ≤ bestMean inst := by
  by_cases hk : k < inst.arms.size
  · exact le_foldr_of_mem (List.mem_range.mpr hk)
  · have hnone : inst.arms[k]? = none := Array.getElem?_eq_none (by omega)
    simp [meanOpt, hnone, bestMean_nonneg inst hmean]

theorem gittinsPolicy_eq (inst : BanditInstance) (histories : Array RewardHistory) :
    gittinsPolicy inst histories =
      ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1 := by
  unfold gittinsPolicy
  rw [← Array.foldl_toList, Array.toList_range]
  rfl

theorem gstep_some (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (arm : BanditArm)
    (heq : inst.arms[i]? = some arm) :
    gstep inst s i = s ∨ gstep inst s i = (i, arm.trueMean) := by
  simp only [gstep, heq]
  by_cases h : gittinsIndex arm inst.discount [] > s.2
  · rw [if_pos h]
    exact Or.inr rfl
  · rw [if_neg h]
    exact Or.inl rfl

theorem gstep_cases (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) :
    gstep inst s i = s ∨ gstep inst s i = (i, meanOpt inst i) := by
  cases h : inst.arms[i]? with
  | none => exact Or.inl (by simp only [gstep, h])
  | some arm =>
    rw [meanOpt_eq_of_get h]
    exact gstep_some inst s i arm h

theorem gstep_lt (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (h : gstep inst s i ≠ s) :
    s.2 < meanOpt inst i := by
  cases heq : inst.arms[i]? with
  | none => exact absurd (by simp only [gstep, heq] : gstep inst s i = s) h
  | some arm =>
    rw [meanOpt_eq_of_get heq]
    by_cases hg : gittinsIndex arm inst.discount [] > s.2
    · simpa [gittinsIndex] using hg
    · exact absurd (by simp only [gstep, heq, if_neg hg] : gstep inst s i = s) h

theorem gstep_ne (inst : BanditInstance) (s : Nat × ℝ) (i : Nat) (hs : 0 ≤ s.2)
    (hlt : s.2 < meanOpt inst i) : gstep inst s i ≠ s := by
  cases heq : inst.arms[i]? with
  | none =>
    rw [meanOpt, heq] at hlt
    simp only [Option.map_none, Option.getD_none] at hlt
    exact absurd hlt (not_lt_of_ge hs)
  | some arm =>
    rw [meanOpt_eq_of_get heq] at hlt
    intro e
    have hg : gittinsIndex arm inst.discount [] > s.2 := by simpa [gittinsIndex] using hlt
    have hstep : gstep inst s i = (i, gittinsIndex arm inst.discount []) := by
      simp only [gstep, heq, if_pos hg]
    rw [hstep] at e
    have h2 := congrArg Prod.snd e
    simp only [gittinsIndex] at h2
    linarith

/-! ### Deux propriétés génériques d'un pli argmax -/

/-- La valeur finale du pli est le maximum de la valeur initiale et des valeurs rencontrées. -/
theorem argmax_value {step : (Nat × ℝ) → Nat → (Nat × ℝ)} {f : Nat → ℝ}
    (H1 : ∀ s i, step s i = s ∨ step s i = (i, f i))
    (H2 : ∀ s i, step s i ≠ s → s.2 < f i)
    (H3 : ∀ s i, 0 ≤ s.2 → s.2 < f i → step s i ≠ s)
    (l : List Nat) (s : Nat × ℝ) (hs : 0 ≤ s.2) :
    (l.foldl step s).2 = max s.2 (l.foldr (fun i acc => max (f i) acc) 0) := by
  induction l generalizing s with
  | nil =>
    show s.2 = max s.2 0
    exact (sup_eq_left.mpr hs).symm
  | cons i l ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    have key : step s i = s ∨ (step s i ≠ s ∧ step s i = (i, f i)) := by
      rcases H1 s i with h | h
      · exact Or.inl h
      · by_cases hd : (i, f i) = s
        · exact Or.inl (h.trans hd)
        · exact Or.inr ⟨fun e => hd (h.symm.trans e), h⟩
    rcases key with h | ⟨hne, h⟩
    · have hfi : f i ≤ s.2 := by
        by_contra hfi
        exact (H3 s i hs (lt_of_not_ge hfi)) h
      rw [h, ← sup_assoc, sup_eq_left.mpr hfi]
      exact ih s hs
    · have hlt := H2 s i hne
      have hfi : 0 ≤ f i := le_trans hs (le_of_lt hlt)
      rw [h]
      simp only [ih (i, f i) hfi]
      exact (sup_eq_right.mpr (le_trans (le_of_lt hlt) le_sup_left)).symm

/-- La valeur finale est portée par l'indice final. -/
theorem argmax_witness {step : (Nat × ℝ) → Nat → (Nat × ℝ)} {f : Nat → ℝ}
    (H1 : ∀ s i, step s i = s ∨ step s i = (i, f i))
    (l : List Nat) (s : Nat × ℝ) (hs : s.2 ≤ f s.1) :
    (l.foldl step s).2 ≤ f (l.foldl step s).1 := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    simp only [List.foldl_cons]
    rcases H1 s i with h | h
    · rw [h]
      exact ih s hs
    · rw [h]
      exact ih _ (le_refl (f i))

/-- La politique de l'indice atteint le maximum des moyennes, à chaque pas. -/
theorem policyMeanAt_gittins (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean)
    (histories : Array RewardHistory) (n : ℕ) :
    policyMeanAt inst (fun _ => gittinsPolicy inst histories) n = bestMean inst := by
  have hA := argmax_value (step := gstep inst) (f := meanOpt inst) (gstep_cases inst) (gstep_lt inst)
    (gstep_ne inst) (List.range inst.arms.size) (0, 0) (le_refl 0)
  have hB := argmax_witness (step := gstep inst) (f := meanOpt inst) (gstep_cases inst)
    (List.range inst.arms.size) (0, 0) (meanOpt_nonneg inst hmean 0)
  have hval : ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).2 = bestMean inst := by
    rw [hA]
    exact sup_eq_right.mpr (bestMean_nonneg inst hmean)
  have h1 : policyMeanAt inst (fun _ => gittinsPolicy inst histories) n =
      policyMeanAt inst (fun _ => ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1) n :=
    congrArg (fun k : Nat => policyMeanAt inst (fun _ => k) n) (gittinsPolicy_eq inst histories)
  have h2 : policyMeanAt inst (fun _ => ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1) n =
      meanOpt inst ((List.range inst.arms.size).foldl (gstep inst) (0, 0)).1 :=
    policyMeanAt_eq inst _ n
  exact h1.trans (h2.trans
    (le_antisymm (meanOpt_le_best inst hmean _) (hval.symm.trans_le hB)))

/-- Toute politique reste sous le maximum des moyennes, à chaque pas. -/
theorem policyMeanAt_le (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (π : Policy) (n : ℕ) :
    policyMeanAt inst π n ≤ bestMean inst := by
  rw [policyMeanAt_eq]
  exact meanOpt_le_best inst hmean _

theorem policyMeanAt_nonneg (inst : BanditInstance)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) (π : Policy) (n : ℕ) :
    0 ≤ policyMeanAt inst π n := by
  rw [policyMeanAt_eq]
  exact meanOpt_nonneg inst hmean _

/-- **Théorème de l'indice de Gittins, dans le régime que ce lac formalise**
    (Gittins 1979, Weber 1992 pour l'énoncé général) : à moyennes connues, la
    politique de l'indice de Gittins maximise la valeur actualisée
    `discountedValue` sur toutes les politiques.

    **Ce que cet énoncé ne dit pas, et qu'il ne prétend pas dire.** Le théorème de
    Gittins porte sur des bras *incertains*, où l'indice arbitre exploration et
    exploitation ; c'est là qu'il diffère du glouton. Ici `gittinsIndex` égale
    `trueMean` (`gittins_index_known_arm`) et la politique de l'indice **coïncide**
    avec la gloutonne (`gittinsPolicy_eq_greedyPolicy`) : l'énoncé est donc
    l'optimalité du glouton à moyennes connues, et il est vrai à ce titre. Le
    régime incertain — donc le théorème dans sa portée réelle — reste hors de ce
    lac. Écrire l'inverse (faire passer ce cas pour le théorème général) serait
    exactement la dégradation que ce fichier refuse.

    **Preuve.** La politique d'indice choisit à chaque pas un bras de moyenne
    maximale (`policyMeanAt_gittins`) : l'indice égale `trueMean`, donc le pli
    argmax de `gittinsPolicy` atteint `bestMean` (lemmes génériques `argmax_value`
    et `argmax_witness` appliqués au pli `gstep`). Chaque terme `γⁿ · μ(π n)` de
    toute politique est alors borné par `γⁿ · bestMean` (`policyMeanAt_le`) avec
    des termes positifs (`policyMeanAt_nonneg`), la série majorante est sommable
    (`summable_geometric_of_lt_one`), et `tsum_mono` conclut. -/
theorem gittins_optimality (inst : BanditInstance)
    (hγ_pos : 0 < inst.discount) (hγ_lt : inst.discount < 1)
    (hmean : ∀ arm ∈ inst.arms, 0 ≤ arm.trueMean) :
    ∀ π : Policy,
      discountedValue inst (fun _ => gittinsPolicy inst (Array.replicate inst.arms.size []))
        ≥ discountedValue inst π := by
  intro π
  have hg := policyMeanAt_gittins inst hmean (Array.replicate inst.arms.size [])
  have hpterm : ∀ n : ℕ,
      inst.discount ^ n * policyMeanAt inst π n ≤ inst.discount ^ n * bestMean inst :=
    fun n => mul_le_mul_of_nonneg_left (policyMeanAt_le inst hmean π n)
      (pow_nonneg (le_of_lt hγ_pos) n)
  have hgsum : Summable (fun n : ℕ => inst.discount ^ n * bestMean inst) :=
    Summable.mul_right _ (summable_geometric_of_lt_one (le_of_lt hγ_pos) hγ_lt)
  have hfsum : Summable (fun n : ℕ => inst.discount ^ n * policyMeanAt inst π n) :=
    hgsum.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg (le_of_lt hγ_pos) n) (policyMeanAt_nonneg inst hmean π n))
      hpterm
  have hgt : (fun n : ℕ =>
      inst.discount ^ n *
        policyMeanAt inst (fun _ => gittinsPolicy inst (Array.replicate inst.arms.size [])) n) =
      (fun n : ℕ => inst.discount ^ n * bestMean inst) := by
    funext n
    rw [hg n]
  unfold discountedValue
  rw [hgt]
  exact hfsum.tsum_mono hgsum hpterm

/-!
## Propriétés structurelles (prouvées, modèle à moyenne connue)

Ce sont les propriétés prouvables de l'indice de Gittins dans le modèle à moyenne
connue que représente `BanditArm`. Elles tiennent définitionnellement / par
réflexivité parce que l'indice égale `trueMean`. L'optimalité dans ce modèle est
prouvée ci-dessus (`gittins_optimality`) ; le régime incertain reste hors de ce lac.
-/

/-- L'indice de Gittins d'un bras connu (historique vide — pas d'incertitude a
    posteriori) égale sa moyenne réelle. Définitionnel dans le modèle à moyenne
    connue : l'indice est calibré à la valeur de retraite `μ`, indépendant de
    `history` et `γ`. -/
theorem gittins_index_known_arm (arm : BanditArm) (γ : ℝ) :
    gittinsIndex arm γ [] = arm.trueMean := by
  rfl

/-- L'indice de Gittins est non-décroissant en le facteur d'actualisation `γ`.

    Dans le modèle à moyenne connue, l'indice est indépendant de `γ` (il égale
    `trueMean` quelle que soit la patience), donc l'inégalité tient *avec
    égalité* — la dépendance en `γ` de l'indice classique provient purement de la
    valeur d'exploration, absente pour un bras connu (`discount_monotone` dans
    `Discount.lean` capture la dépendance en `γ` de la *valeur actualisée* du
    côté `ℝ`).

    **Prouvé (#4039 Barrière B close).** Après le port `Float → ℝ` de
    `BanditArm.trueMean` / `BanditInstance.discount`, le but se réduit à
    `arm.trueMean ≤ arm.trueMean` sur `ℝ`, qui tient par réflexivité (`le_refl`).
    L'ancienne verrue d'ordre sur `Float` (`≤` IEEE 754 non réflexif, pas
    d'instance `Preorder Float`) est partie : une moyenne de bandit est un nombre
    réel, jamais `NaN`. -/
theorem gittins_index_monotone_discount (arm : BanditArm) (γ₁ γ₂ : ℝ)
    (h : γ₁ ≤ γ₂) :
    gittinsIndex arm γ₁ [] ≤ gittinsIndex arm γ₂ [] := by
  simp only [gittinsIndex]
  apply le_refl

/-- Politique gloutonne (myope) : toujours jouer le bras de moyenne réelle la plus
    élevée. C'est le même argmax que `gittinsPolicy` mais lu directement sur
    `arm.trueMean` plutôt que via l'indice de Gittins. -/
noncomputable def greedyPolicy (inst : BanditInstance) : Nat :=
  ((Array.range inst.arms.size).foldl
    (fun (best : Nat × ℝ) i =>
      match inst.arms[i]? with
      | none => best
      | some arm =>
        let g := arm.trueMean
        if g > best.2 then (i, g) else best)
    (0, 0)).1

/-- Dans le modèle à moyenne connue, la politique de Gittins **coïncide** avec la
    politique gloutonne, quelle que soit l'historique observé : l'indice de Gittins
    égale `trueMean` (`gittins_index_known_arm`), donc les deux argmax portent sur la
    même quantité. La preuve est définitionnelle (réduction à l'identité des deux
    plis après débrouillage de `gittinsIndex`).

    C'est précisément pourquoi l'ancien énoncé « Gittins bat greedy » était vide ici :
    la domination de la politique de Gittins sur l'approche gloutonne n'apparaît que
    dans le régime à croyances incertaines (posterior Beta–Bernoulli, exploration),
    qui requiert la machinerie arrêt-optimal / Bellman absente de Mathlib — hors de
    ce lac. Dans le modèle à bras connus, Gittins = greedy, point. -/
theorem gittinsPolicy_eq_greedyPolicy (inst : BanditInstance)
    (histories : Array RewardHistory) :
    gittinsPolicy inst histories = greedyPolicy inst := by
  unfold gittinsPolicy greedyPolicy gittinsIndex
  rfl

end Gittins
