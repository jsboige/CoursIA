/-
Copyright (c) 2026 CoursIA. Tous droits réservés.
Distribué sous licence Apache 2.0 comme décrit dans le fichier LICENSE.

## Livrable B (#9568) — le fragment « fenêtre à marge » (premier cran Spartan logic)

Module compagnon de `Conway.Life.HashlifeCorrectness` (l'infrastructure de correction
`hashlife_correct` / `centralCorrect` / `centralCorrect_mem`, c.153) et du bestiaire
`Conway.Life.AdversarialBattery` (#9589). Il formalise le **premier cran de relativisation
géométrique** du cadrage user (2026-08-06, issue #9568) : prouver que Hashlife « marche
bien en Spartan logic » — une correction **relative/bornée**, connue pour être bien plus
facile que l'universelle et **suffisante pour les corollaires réels visés**.

### Le fragment

Le fragment des configurations dont le **support tient dans la fenêtre centrale avec une
marge de garde égale à l'horizon `2^k`** : chaque cellule vivante est à au moins `2^k`
cellules de la frontière du domaine MacroCell, donc sur les `2^k` générations de
l'horizon, **rien ne peut jamais saigner hors de la fenêtre** — le cône de lumière
Chebyshev de rayon `2^k` reste strictement à l'intérieur de la marge.

Prédicat candidat :
  `supportInMargin c k := BoxAssezGrandN (c.toGrid (0, 0)) (2^k)`

On utilise la variante **n-aware** `BoxAssezGrandN` (padding `max 2 n`, satisfiable pour
tout `n`) plutôt que la fixed-frame `BoxAssezGrand` (plafonnée à `n ≤ 2` par
`boxAssezGrand_nonempty_le_two`) : c'est ce qui rend le fragment **satisfiable pour tout
horizon `2^k`** et valide l'argument de suffisance « choisir `k` par horizon » ci-dessous.
Le sanity-check `cexBlock1_supportInMargin_k2` exhibe `2^2 = 4` sur le bloc 2×2 —
impossible avec la fixed-frame, possible ici.

### L'énoncé-cadre `hashlife_correct_margin` (sorry documenté, verdict INTRINSIC)

Sous le fragment `supportInMargin c k` et l'hypothèse de correction centrale
`centralCorrect c k` (le whnf-wall bypass de c.153), l'égalité de grille globale
`evolveHashlifeFast (2^k) (c.toGrid (0,0)) = evolve (2^k) (c.toGrid (0,0))` tient sur tout
l'horizon `2^k`. La preuve requiert l'**assemblage borné P4/P5** — comment `centralCorrect`
(correction MacroCell-level au niveau `k`) se relève en égalité de grille globale via la
récursion Hashlife, avec la marge contenant le cône de lumière à chaque saut. Cet
assemblage est le contenu des PR #9745/#9760 d'ai-01 (c.92–c.94, `p4_nw_overlap_wall`
sorry 10→9) et reste le cœur de recherche ouvert. L'énoncé est livré comme **cadre**
(acceptance B : sorry documenté acceptable au premier commit), pas comme une preuve
manquée — verdict INTRINSIC sur la partie non prouvée, avec la raison.

### Pourquoi ce fragment GÉOMÉTRIQUE suffit pour les corollaires réels

La « Spartan logic » au sens strict (still lifes + gliders, vocabulaire Goucher) est un
raffinement ultérieur ; ce fragment géométrique la précède et suffit déjà :

1. **Machine de Turing finie (T pas)** : toute computation de MT pour `T` pas s'embed dans
   le fragment en choisissant `k` tel que `2^k ≥ T` (horizon) avec la marge de garde. L'aspect
   non-borné en temps se traite par **ré-invocation à `k` croissant** (le wrapper Hashlife
   standard « expand puis récurse ») — chaque horizon instancié vit dans le fragment.
2. **Tuile OTCA / réplication Gemini** : ces patterns ont un support borné connu ; on
   choisit `k` par la taille du pattern + horizon de réplication, et la marge contient le
   cône de lumière de la phase de réplication.
3. **GOL-dans-GOL** : l'émulation d'un GOL fini dans un GOL plus grand s'embed avec marge
   par construction (le GOL hôte fournit la fenêtre centrale, l'invité le support).

### Contraintes

FR canonique + sibling `_en` (gate #4980 : refus merge FR-only). Le `sorry` documenté est
accepté explicitement au titre de l'acceptance B. Sanity-checks réels (décidables au
kernel) sur le bestiaire ci-dessous. EPIC #3846 / #6724 / #9568.
-/

/-
  Convention i18n (EPIC #4980, décision user 2026-07-04) : ce fichier est **FR
  canonique**, avec son miroir anglais dans le fichier sibling
  `HashlifeMarginFragment_en.lean`. Les énoncés de théorèmes, les tactiques Lean, les noms
  de lemmes et les références Mathlib restent en anglais (compat Mathlib 4) ; seules les
  docstrings et ce bloc d'en-tête diffèrent entre les deux fichiers.
-/

import Conway.Life.AdversarialBattery
import Conway.Life.HashlifeCorrectness
import Conway.Life.LightCone
import Conway.Life.Oscillators
import Conway.Life.PatternTour

namespace Conway
namespace Life
open MacroCell

/-! ## Le prédicat de fragment `supportInMargin` -/

/-- **Le fragment « fenêtre à marge » (Livrable B, #9568).** Le support de la cellule
    `c` (rendu en grille à l'origine) tient dans la fenêtre centrale avec une marge de
    garde égale à l'horizon `2^k` : chaque cellule vivante est à au moins `2^k` de la
    frontière du domaine MacroCell. Sur les `2^k` générations de l'horizon, le cône de
    lumière Chebyshev (rayon `2^k`) reste strictement à l'intérieur de la marge, donc
    **rien ne saigne hors de la fenêtre**.

    On utilise la variante **n-aware** `BoxAssezGrandN` (padding `max 2 n`, satisfiable
    pour tout `n`) plutôt que la fixed-frame `BoxAssezGrand` (plafonnée à `n ≤ 2` par
    `boxAssezGrand_nonempty_le_two`) : c'est ce qui rend le fragment satisfiable pour tout
    horizon `2^k` et valide l'argument de suffisance « choisir `k` par horizon ». -/
def supportInMargin (c : MacroCell) (k : Nat) : Prop :=
  BoxAssezGrandN (c.toGrid (0, 0)) (2^k)

/-- **Décidabilité du fragment** (compagnon de l'instance `Decidable (BoxAssezGrandN)`,
    HashlifeCorrectness L227). `supportInMargin` est une `def ... : Prop` séparée, donc
    l'instance `Decidable (BoxAssezGrandN g n)` ne se propage pas automatiquement à travers
    elle (Lean ne réduit pas une `def` non-`@[reducible]` lors de la synthèse d'instance).
    On déclare l'instance compagnon, exactement comme `BoxAssezGrandN` déclare la sienne
    au-dessus de l'instance `Decidable` native — pattern canonique du codebase. -/
instance (c : MacroCell) (k : Nat) : Decidable (supportInMargin c k) :=
  inferInstanceAs (Decidable (BoxAssezGrandN (c.toGrid (0, 0)) (2^k)))

/-- **Trivialité du fragment** (relocalisé c.8206, #9568). `supportInMargin`
    contient TOUTE MacroCell à TOUT horizon `k` — c'est une **tautologie**,
    prouvé sur place depuis `boxAssezGrandN_trivial` (à côté de
    `BoxAssezGrandN` dans `Foundation`, c.8206). L'hypothèse
    `h_margin : supportInMargin c k` de `hashlife_correct_margin` ne restreint
    donc rien ; voir la note *inconditionnel-en-attente* dans la docstring
    de ce théorème. -/
theorem supportInMargin_trivial (c : MacroCell) (k : Nat) :
    supportInMargin c k :=
  boxAssezGrandN_trivial _ _

/-! ## L'énoncé-cadre `hashlife_correct_margin` (sorry documenté, INTRINSIC)

Sous le fragment + `centralCorrect c k`, l'égalité de grille globale
`evolveHashlifeFast (2^k) (c.toGrid (0,0)) = evolve (2^k) (c.toGrid (0,0))` tient sur
l'horizon `2^k`. Le `sorry` est l'assemblage borné P4/P5 (ai-01, #9745/#9760) : comment
`centralCorrect` (correction MacroCell-level) se relève en égalité globale via la récursion
Hashlife, la marge contenant le cône de lumière à chaque saut. Énoncé-cadre (acceptance B),
pas une preuve manquée. -/

/-- **Correction Hashlife relative au fragment « fenêtre à marge » (Livrable B, #9568).**
    Si le support de `c` tient dans la fenêtre centrale avec marge de garde `2^k`
    (`supportInMargin`), et si la correction centrale `centralCorrect c k` tient au
    niveau `k`, alors `evolveHashlifeFast` coïncide avec l'évolution de référence `evolve`
    sur tout l'horizon `2^k` — la marge garantit qu'aucun cône de lumière ne saigne hors de
    la fenêtre pendant la récursion Hashlife.

    **Suffisance pour les corollaires réels** (le cœur pédagogique de ce Livrable B) :
    toute computation bornée s'embed dans le fragment en choisissant `k` par horizon.
    (1) **MT finie (T pas)** : choisir `2^k ≥ T` + marge ; l'aspect non-borné en temps se
    traite par ré-invocation à `k` croissant (wrapper « expand puis récurse »). (2) **Tuile
    OTCA / réplication Gemini** : support borné connu, `k` par taille + horizon de
    réplication. (3) **GOL-dans-GOL** : l'émulation d'un GOL fini dans un GOL plus grand
    s'embed avec marge par construction. La Spartan logic stricte (still lifes + gliders,
    vocabulaire Goucher) est un raffinement ultérieur de ce fragment géométrique.

    **Verdict sur la preuve : INTRINSIC.** Le pont de `centralCorrect` (correction
    MacroCell-level) vers l'égalité de grille globale requiert l'assemblage borné P4/P5 —
    `p4_nw_overlap_wall` et sa chaîne helper 4-stage (PR #9745/#9760, ai-01 c.92–c.94,
    sorry 10→9). C'est le cœur de recherche ouvert ; cet énoncé en est le cadre honnête
    (acceptance B : sorry documenté acceptable au premier commit).

    **Note de cadrage (c.212, 2026-08-11) — *inconditionnel-en-attente*.** Le prédicat
    `supportInMargin` est une **tautologie** (prouvé par `supportInMargin_trivial`,
    JumpCapture.lean:120) : `gridFrameN n g` pad par `max 2 n ≥ n` et `cellMargin` côté
    proche est non strict, donc `BoxAssezGrandN g n` est vraie pour **toute** grille et
    **tout** `n`. L'hypothèse `h_margin : supportInMargin c k` ne restreint donc rien —
    l'énoncé effectif est l'inconditionnel complet, sous un habillage géométrique qui ne
    relativise pas. La vraie relativisation est ailleurs (prédicat `jumpCaptured`,
    JumpCapture.lean §3, avec témoin `jumpCaptured_not_trivial`). Ce `sorry` reste donc
    le **cœur de recherche ouvert**, indépendamment de la fragilité de son habillage —
    verdict INTRINSIC préservé, contenu scientifique non-affaibli par ce constat. -/
theorem hashlife_correct_margin (c : MacroCell) (k : Nat)
    (h_margin : supportInMargin c k) (h_central : centralCorrect c k) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) := by
  -- INTRINSIC: bounded P4/P5 assembly (ai-01, #9745/#9760). The margin `supportInMargin`
  -- contains the Chebyshev light-cone (radius 2^k) of the jump, so the hashlife recursion
  -- never reads outside the central window; `centralCorrect` (c.153 whnf-wall bypass) then
  -- lifts to the global grid equality over the horizon. The inductive lift through the
  -- MacroCell recursion (`p4_nw_overlap_wall` and the offset-matching assembly) is the
  -- open P4/P5 heart — sorry documenté (acceptance B).
  sorry

/-! ## Assemblage P4.4 — réduction sorry-stable (tranche 2, #13483)

Diagnostic du 2026-09-04 (c.5539811910) : toutes les briques préliminaires sont prouvées
(`p5_large_n_jumpN` b3', P4 complet, les 4 murs bornés sans sorry) — le sorry de
`hashlife_correct_margin` est l'assemblage lui-même. Décomposition :

- **L1** — l'hypothèse `h_margin` est gratuite : `supportInMargin` est tautologique
  (`supportInMargin_trivial`), l'énoncé effectif est l'inconditionnel sous `centralCorrect`.
- **L2** — le but se réduit à l'hypothèse de la machine N : `hashlife_correctN` (prouvé,
  HashlifeCorrectness) donne l'égalité globale dès `hcap : ∀ t ≤ 2^k, jumpCaptured …`.
  C'est le lemme ci-dessous, sorry-free.
- **L3 (cœur ouvert)** — relever `centralCorrect c k` (égalité de grille RESTREINTE à la
  fenêtre finale) en `hcap` (confinement de la TRAJECTOIRE entière). C'est l'assemblage
  borné P4/P5 proprement dit : un argument de structure de la récursion Hashlife (la marge
  contient le cône de lumière à chaque saut), PAS un argument de réversibilité — le GoL
  n'est pas réversible, le cône rétrograde ne contraint pas les états intermédiaires.
- **L4** — la jambe d'égalité : `centralCorrect` est une égalité restreinte, le but est
  global ; la fermeture exige que les deux grilles portent leur support dans la fenêtre
  (`jumpCaptured` du final + borne forward du support de `evolve`).

`hashlife_correct_margin c k h_margin h_central` se déchargerait par
`hashlife_correct_margin_of_hcap c k h_central (L3 c k h_central)` : L3/L4 sont les seuls
maillons ouverts. -/

/-- **P4.4 L2 — copie locale byte-identical de `jumpCaptured`** (pattern
    d'inlining du lake, cf HashlifeCorrectness L6436 : le `jumpCaptured` que
    consomme `hashlife_correctN` y est `private` — inline de
    `Conway.Life.JumpCapture.jumpCaptured` pour casser le cycle d'import
    A↔B, `JumpCapture.lean` important CE module). Ce module ne peut donc ni
    voir le private ni importer `JumpCapture` (cycle) : même remède, copie
    byte-identical. La defeq des corps identiques (delta-unfolding des deux
    `def` semi-reducibles) fait passer l'appel à `hashlife_correctN` ci-dessous. -/
private def jumpCapturedF (c : MacroCell) : Bool :=
  (evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))).all fun p =>
    decide ((2 ^ c.level : Int) ≤ p.1) &&
    decide (p.1 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) &&
    decide ((2 ^ c.level : Int) ≤ p.2) &&
    decide (p.2 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int))

/-- **Interface (c) tranche 3, étape 1 — dépliage propositionnel de `jumpCapturedF`.**
    Même preuve que `jumpCaptured_iff` (JumpCapture L264), répliquée localement :
    ce module ne peut pas importer `JumpCapture` (cycle d'import, cf docstring de
    `jumpCapturedF` ci-dessus). C'est la porte d'entrée du corridor (LightCone,
    langage `isAlive`) dans le prédicat Bool que `hcap` exige. -/
theorem jumpCapturedF_iff (c : MacroCell) :
    jumpCapturedF c = true ↔
      ∀ p ∈ evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0)),
        (2 ^ c.level : Int) ≤ p.1 ∧
          p.1 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int) ∧
          (2 ^ c.level : Int) ≤ p.2 ∧
          p.2 < (2 ^ c.level : Int) + ((2 ^ (c.level + 1) : Nat) : Int) := by
  unfold jumpCapturedF
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have hb := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    tauto
  · intro h p hp
    have hb := h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- **Interface (c) tranche 3, étape 2 — le corridor forward ferme le saut dès
    que la fenêtre absorbe la dérive.** Pont entre le langage du corridor
    (`evolve_support_dilation_from`, brique (a-b) de la tranche 3, LightCone :
    confinement `isAlive` de la trajectoire) et le prédicat Bool `jumpCapturedF` :
    si le support de la grille paddée tient dans la boîte `[a, b)` (`h₀`) et que
    la boîte dilatée de `2^c.level` — la dérive forward maximale du saut — reste
    dans la fenêtre du test `[2^lvl, 2^lvl + 2^(lvl+1))²` (`hwin1..4`), alors le
    saut est capturé. La preuve ne fait aucune hypothèse de réversibilité (le GoL
    n'est pas réversible) : le relais forward borne la dérive depuis `t₀ = 0`,
    l'inclusion de fenêtres est linéaire. Les hypothèses `h₀`/`hwin` sont ce que
    la partie géométrique de L3 (caractériser le niveau de la reconstruction le
    long de la trajectoire) doit établir — ce lemme en est la cloison nette :
    confinement forward [prouvé par le corridor] séparé de géométrie de fenêtre
    [ouverte]. Les bornes de `hwin` portent le cast nat explicite
    `((2 ^ c.level : Nat) : Int)` — même atome que celle du corridor (sinon la
    puissance est forcée dans Int et omega la voit déconnectée). -/
theorem jumpCapturedF_of_dilation (c : MacroCell) (a b : Int × Int)
    (h₀ : ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = true →
      a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2)
    (hwin1 : ((2 ^ c.level : Nat) : Int) ≤ a.1 - ((2 ^ c.level : Nat) : Int))
    (hwin2 : b.1 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int))
    (hwin3 : ((2 ^ c.level : Nat) : Int) ≤ a.2 - ((2 ^ c.level : Nat) : Int))
    (hwin4 : b.2 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) :
    jumpCapturedF c = true := by
  rw [jumpCapturedF_iff]
  intro p hp
  have hq : isAlive (evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))) p = true := by
    rw [isAlive]
    exact List.elem_iff.mpr hp
  obtain ⟨c1, c2, c3, c4⟩ :=
    evolve_support_dilation_from 0 (2 ^ c.level) ((padCenter2 c).toGrid (0, 0)) a b
      (Nat.zero_le _) h₀ p hq
  simp only [Nat.sub_zero] at c1 c2 c3 c4
  -- le but (issu de la définition) parle en `(2 ^ lvl : Int)` (pow dans Int) :
  -- la relation avec le cast nat du corridor est fournie explicitement, puis
  -- tout est linéaire.
  have hpow : (2 ^ c.level : Int) = ((2 ^ c.level : Nat) : Int) := by
    exact (Nat.cast_pow 2 c.level).symm
  omega

/-! ### Tranche 17 — le corridor dilaté ne peut capturer que du vide

`jumpCapturedF_of_dilation` transforme une hypothèse géométrique (`h₀` : le
support paddé vit dans une boîte `[a, b)`) en une capture, à condition que la
boîte **contienne le corridor de test** : `hwin1`/`hwin3` demandent
`2 · 2^lvl ≤ a₁` (resp. `a₂`), `hwin2`/`hwin4` demandent
`b₁ ≤ 2^(lvl+1)` (resp. `b₂`). Ces quatre bornes sont **conjointement
contradictoires** : elles forcent `2 · 2^lvl ≤ a₁ ≤ p₁ < b₁ ≤ 2 · 2^lvl` pour
tout point `p` du support. La route géométrique ne s'applique donc qu'à une
grille paddée **vide** — et sur le vide la capture est triviale, donc le
théorème ne dit rien de la classe L3.

C'est un résultat d'**impossibilité**, et il documente une impasse : toute
classe close du fragment doit passer par l'**invariance temporelle exacte**
(`hcap_of_period_mod`, tranches 8b/15/16) ou par l'argument de boîte, jamais
par un élargissement géométrique du corridor. La tranche ne fait pas avancer
L3 ; elle évite qu'un cycle futur rouvre cette route. -/

/-- **Le corridor dilaté ne capture que du vide.** Si le support paddé vérifie
    `h₀` et si les quatre bornes de corridor de `jumpCapturedF_of_dilation`
    tiennent, alors la grille paddée n'a **aucun** point vivant. La preuve est
    l'arithmétique du corridor : `hwin1`/`hwin2` donnent
    `b₁ ≤ 2^(lvl+1) = 2 · 2^lvl ≤ a₁`, alors que `h₀` exigerait `a₁ ≤ p₁ < b₁`. -/
theorem dilation_window_forces_empty (c : MacroCell) (a b : Int × Int)
    (h₀ : ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = true →
      a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2)
    (hwin1 : ((2 ^ c.level : Nat) : Int) ≤ a.1 - ((2 ^ c.level : Nat) : Int))
    (hwin2 : b.1 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int))
    (hwin3 : ((2 ^ c.level : Nat) : Int) ≤ a.2 - ((2 ^ c.level : Nat) : Int))
    (hwin4 : b.2 + ((2 ^ c.level : Nat) : Int) ≤
      ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int)) :
    ∀ p, isAlive ((padCenter2 c).toGrid (0, 0)) p = false := by
  intro p
  cases h : isAlive ((padCenter2 c).toGrid (0, 0)) p with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨h1, h2, _, _⟩ := h₀ p h
    -- le corridor lie `2^(lvl+1)` à `2 · 2^lvl` : c'est le seul fait non
    -- linéaire, fourni explicitement avant de laisser `omega` conclure.
    have h2L : ((2 ^ (c.level + 1) : Nat) : Int)
        = ((2 ^ c.level : Nat) : Int) + ((2 ^ c.level : Nat) : Int) := by
      rw [pow_succ]
      push_cast
      ring
    omega

/-- **Une période se répète** (copie locale byte-identical de
    `evolve_mulJ_of_period`, JumpCapture — ce module ne peut pas
    l'importer, cycle A↔B, cf docstring de `jumpCapturedF`) : si `g` est de
    période `T` (au sens faible `evolve T g = g`), alors tout multiple
    `m·T` d'étapes la ramène à elle-même. Par induction sur `m` via
    `evolve_add`. -/
theorem evolve_mulF_of_period {T : Nat} (g : Grid)
    (hper : evolve T g = g) (m : Nat) :
    evolve (m * T) g = g := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (m + 1) * T = m * T + T := by ring
    rw [hsplit, evolve_add, hper, ih]

/-- **Borne de domaine d'une cellule bien formée** (copie locale
    byte-identical de `cellWf_toGrid_bounds`, JumpCapture L475 — cycle
    d'import A↔B, cf ci-dessus) : toute cellule vivante du `toGrid` d'une
    `MacroCell` bien formée (au sens `cellWf`) de niveau `n` vit dans le
    carré `[r0, r0 + 2^n) × [c0, c0 + 2^n)`. Induction sur `cellWf` :
    chaque feuille émet au plus son coin, chaque nœud distribue ses quatre
    enfants de niveau `n` sur les quadrants d'offset `0` ou `2^n`, donc le
    nœud de niveau `n+1` couvre `[·, · + 2^(n+1))`. -/
theorem cellWfF_toGrid_bounds {c : MacroCell} (hc : cellWf c) (r0 c0 : Int)
    {p : Int × Int} (hp : p ∈ c.toGrid (r0, c0)) :
    r0 ≤ p.1 ∧ p.1 < r0 + (2 ^ c.level : Int) ∧
      c0 ≤ p.2 ∧ p.2 < c0 + (2 ^ c.level : Int) := by
  induction hc generalizing r0 c0 with
  | leaf b =>
    rw [mem_toGrid] at hp
    cases b with
    | true =>
      simp only [MacroCell.toCellsAux, Prod.fst, Prod.snd, List.mem_singleton] at hp
      obtain ⟨hrr, hcc⟩ : p.1 = r0 ∧ p.2 = c0 := Prod.ext_iff.mp hp
      subst hrr hcc
      simp only [MacroCell.level, pow_zero]
      omega
    | false => simp [MacroCell.toCellsAux] at hp
  | node hnw hne hsw hse hne_lvl hsw_lvl hse_lvl inw ine isw ise =>
    rename_i nw ne sw se
    simp only [mem_toGrid, MacroCell.toCellsAux, List.mem_append, or_assoc] at hp
    push_cast at hp
    have hlvl : MacroCell.level (MacroCell.node nw ne sw se) = nw.level + 1 := by
      simp only [MacroCell.level]; omega
    have hpos : (0 : Int) ≤ 2 ^ nw.level := by positivity
    rcases hp with hp | hp | hp | hp
    · have hb := inw r0 c0 (mem_toGrid.mpr hp)
      rw [hlvl, pow_succ]
      omega
    · have hb := ine r0 (c0 + (2 ^ nw.level : Int)) (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega
    · have hb := isw (r0 + (2 ^ nw.level : Int)) c0 (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega
    · have hb := ise (r0 + (2 ^ nw.level : Int)) (c0 + (2 ^ nw.level : Int))
        (mem_toGrid.mpr hp)
      simp only [← hne_lvl, ← hsw_lvl, ← hse_lvl] at hb
      rw [hlvl, pow_succ]
      omega

/-- **Interface (c) tranche 3, étape 3 — la classe périodique `T ∣ 2^k` est
    capturée.** Version `jumpCapturedF` du critère 3
    (`jumpCaptured_of_period_divides`, JumpCapture L533) : tout motif de
    période `T ≥ 1` divisant l'horizon du jump `2^c.level`, porté par une
    cellule bien formée de niveau `k ≥ 1`, satisfait le prédicat de capture.
    La génération finale du jump est le motif lui-même (période répétée),
    inchangé dans son cadrage `padCenter2` — donc dans la fenêtre centrale
    par la géométrie `[3·2^(k-1), 5·2^(k-1)) ⊂ [2^k, 3·2^k)`.

    **Complément orthogonal du corridor** (étape 2,
    `jumpCapturedF_of_dilation`) : le corridor exige une fenêtre qui absorbe
    la dérive forward `2^lvl` — arithmétiquement fermée au niveau plein pour
    tout contenu non vide (les `hwin` forcent une boîte de largeur nulle).
    La classe périodique, elle, ne dérive pas du tout : l'invariance
    temporelle exacte `evolve T g = g` remplace la sur-approximation du
    corridor. C'est la classe hcap-atteignable identifiée par le scoping
    tranche 3 (c.5551593604) : natures mortes (`T = 1`) et oscillateurs à
    période dyadique (`T ∣ 2^k`), les témoins du langage multi-cycles. -/
theorem jumpCapturedF_of_period_divides (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {T : Nat} (_hT : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hdiv : T ∣ 2 ^ c.level) :
    jumpCapturedF c = true := by
  have hcw : cellWf c := cellWf_of_wf c hwf
  obtain ⟨m, hm⟩ := hdiv
  have hself : evolve (2 ^ c.level) (c.toGrid (0, 0)) = c.toGrid (0, 0) := by
    rw [hm, Nat.mul_comm]
    exact evolve_mulF_of_period _ hper m
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int), (3 * 2 ^ (c.level - 1) : Int))
          (c.toGrid (0, 0)) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hself]
  rw [jumpCapturedF_iff]
  intro p hp
  rw [hfinal, mem_shift] at hp
  -- Bornes du contenu dans son propre cadrage `[0, 2^c.level)²`…
  obtain ⟨hb1, hb2, hb3, hb4⟩ := cellWfF_toGrid_bounds hcw 0 0 hp
  dsimp only at hb1 hb2 hb3 hb4
  -- …et relations linéaires entre les trois atomes `2^(c.level-1)`,
  -- `2^c.level`, `2^(c.level+1)` — le reste est `omega`.
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  omega

/-- **Corollaire still-life** (`T = 1`) : toute nature morte — motif avec
    `evolve 1 g = g`, au sens fort un point fixe de `step` — est capturée
    à tout niveau `k ≥ 1`. C'est la forme consommable de la classe pour
    les objets Life usuels (bloc, ruche, pain, baril…) : le premier maillon
    de L3 pour la classe `T = 1` — quel que soit `t ≤ 2^k`, `evolve t g = g`
    et la reconstruction de la trajectoire est la cellule elle-même. -/
theorem jumpCapturedF_of_still_life (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level)
    (hfix : evolve 1 (c.toGrid (0, 0)) = c.toGrid (0, 0)) :
    jumpCapturedF c = true :=
  jumpCapturedF_of_period_divides c hwf hlvl (T := 1) (by omega) hfix (by omega)

/-- **P4.4 L2 (réduction sorry-stable).** L'égalité globale du cadre se réduit à
    l'hypothèse de capture de trajectoire de la machine N : `hashlife_correctN` (prouvé)
    clôt le but dès `hcap`. Les maillons ouverts sont L3 (relever `centralCorrect c k`
    en `hcap`) et L4 (égalité restreinte → globale). -/
theorem hashlife_correct_margin_of_hcap (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hcap : ∀ t ≤ 2^k, jumpCapturedF
      (gridToMacroCellWithOffset (evolve t (c.toGrid (0, 0)))).2 = true) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correctN (2^k) (c.toGrid (0, 0)) hcap

/-! ### Tranche 18 — l'hypothèse `h_central` est gratuite (inventaire P4.4)

`hashlifeResult_central_correct` (HashlifeCorrectness, **prouvé** : induction forte
sur `k`, base `hashlifeResult_central_correct_base` + pas inductif
`p4_succ_membership` nourri par les deux vagues `p4_wave1_ih`/`p4_wave2_ih` et les
murs bornés) énonce exactement le corps de `centralCorrect`. Donc **`centralCorrect
c k` vaut pour toute cellule bien formée de niveau `k + 2`** : à l'indexation
naturelle, l'hypothèse `h_central` du cadre ne coûte rien — au même titre que
`h_margin` (L1, `supportInMargin` tautologique). L'énoncé effectif de
`hashlife_correct_margin` se réduit donc **exactement à L3** : relever
`centralCorrect` en `hcap` (capture de la trajectoire entière `∀ t ≤ 2^k`).

La brique de traversée existe déjà, prouvée : les murs
`p4_{nw,ne,se,sw}_overlap_wall` (Walls/, sorry-free -- NW, NE et SW privés, SE
public depuis le découpage #23234) donnent l'accord
**pointwise** entre la trajectoire de référence `evolve (2^(k-1))` de la grille
parent et la reconstruction `node R1 R2 R4 R5` du second flot, sur chaque
sous-fenêtre `[2^k, 2^k + 2^((k-1)+1))²` et sa boîte Chebyshev `2^(k-1)`, sous
`centralCorrect` des quatre nœuds de recombinaison. Le résidu L3 est
l'itération de cet accord le long de la décomposition dyadique de `t`. -/

/-- **`centralCorrect` est un théorème à l'indexation naturelle.** Pour toute
    cellule bien formée de niveau `k + 2`, l'hypothèse `h_central` du cadre
    `hashlife_correct_margin` s'obtient gratuitement — le contenu du cadre se
    reporte tout entier sur L3 (`hcap`). -/
theorem centralCorrect_free_of_wf (c : MacroCell) (k : Nat)
    (hwf : c.wf = true) (hlvl : c.level = k + 2) :
    centralCorrect c k :=
  hashlifeResult_central_correct c k hwf hlvl

/-! ### Tranche 19 — le support initial est déjà dans la fenêtre du test

Toute preuve de `jumpCapturedF c = true` est un énoncé de **constance** : le
support de `evolve (2^lvl) ((padCenter2 c).toGrid (0, 0))` doit rester dans la
fenêtre `[2^lvl, 2^lvl + 2^(lvl+1))²` du prédicat. Le lemme ci-dessous établit
le point de départ : **à `t = 0`, le support y est déjà** — le double
rembourrage centre le contenu de `c` dans `[3·2^(k-1), 5·2^(k-1))²`, inclus
dans la fenêtre dès `1 ≤ k`. La capture est donc exactement « rien n'en sort
pendant `2^lvl` pas » : chaque classe close du fragment (natures mortes,
périodiques, vaisseaux) montre que la trajectoire y ramène le support ;
l'assemblage P4 (itération des murs) devra montrer qu'il **y reste** à chaque
saut. Le résidu L3 est désormais un pur énoncé de confinement relatif à une
fenêtre qui, initialement, contient le support. -/

/-- **Le support paddé vit dans la fenêtre du test (diagonale `t = 0` de la
    capture).** Compose la géométrie du rembourrage central
    (`padCenter2_toGrid_shift` : contenu translaté de `3·2^(k-1)` sur chaque
    axe) avec la borne de support d'une cellule wf (`cellWfF_toGrid_bounds` :
    support dans `[0, 2^k)²`) : le support de `(padCenter2 c).toGrid (0, 0)`
    vit dans `[3·2^(k-1), 5·2^(k-1))²`, inclus dans la fenêtre
    `[2^k, 2^k + 2^(k+1))²` du prédicat `jumpCapturedF` dès `1 ≤ c.level`.
    Brique géométrique commune des preuves de capture — à l'instant initial
    la fenêtre contient le support ; capturer le saut, c'est montrer qu'il
    n'en sort pas à l'horizon `2^lvl`. -/
theorem padCenter2_support_in_window (c : MacroCell) (hc : cellWf c)
    (hk : 1 ≤ c.level) {p : Int × Int}
    (hp : p ∈ (padCenter2 c).toGrid (0, 0)) :
    ((2 ^ c.level : Nat) : Int) ≤ p.1 ∧
      p.1 < ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int) ∧
      ((2 ^ c.level : Nat) : Int) ≤ p.2 ∧
      p.2 < ((2 ^ c.level : Nat) : Int) + ((2 ^ (c.level + 1) : Nat) : Int) := by
  rw [padCenter2_toGrid_shift c hk, mem_shift] at hp
  obtain ⟨b1, b2, b3, b4⟩ := cellWfF_toGrid_bounds hc 0 0 hp
  -- puissances reliées en un seul atome `s = 2^(k-1)` pour omega
  have hkl : c.level - 1 + 1 = c.level := Nat.sub_add_cancel hk
  have h2 : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    conv_lhs => rw [← hkl]
    rw [pow_succ]
    ring
  have hcast : ((2 ^ c.level : Nat) : Int) = (2 ^ c.level : Int) :=
    (Nat.cast_pow 2 c.level).symm
  have h4 : ((2 ^ (c.level + 1) : Nat) : Int) = 4 * (2 ^ (c.level - 1) : Int) := by
    rw [Nat.cast_pow]
    conv_lhs => rw [show c.level + 1 = c.level - 1 + 2 from by omega]
    rw [pow_add, pow_two]
    ring
  dsimp only at b1 b2 b3 b4
  omega

/-! ### Tranche 20 — restitution publique du mur NW (`wall_nw_agreement`)

L'inventaire P4.4 (tranche 18) a nommé les quatre murs `p4_{nw,ne,se,sw}_overlap_wall`
de `Walls/` comme briques de croisement du résidu L3 : l'accord point par point, sur
la sous-fenêtre centrale, entre la trajectoire de référence et la reconstruction
seconde vague. Trois de ces murs (NW, NE, SW) restent **privés** dans leurs fichiers —
l'assemblage P4 (itération dyadique de l'accord le long de la décomposition de `t`) ne
peut pas les invoquer depuis ce fragment ; le quatrième, SE, est devenu public avec le
découpage #23234 (`Walls/SE/Overlap.lean`). La tranche restitue le mur NW sous le toit
du fragment
en énoncé **public** `wall_nw_agreement`, exclusivement à partir des briques
publiques de `Foundation` : `p4_nw_parent_agree_n*`, `p4_nw_rside_char_*`,
`evolve_box_agree_local`, `p4_isAlive_toGrid_shift`, `coord_bound_of_chebDist_le`.
Énoncé et preuve sont la copie fidèle du mur original — cette tranche ne déprivatise
aucun mur de `Walls/` (le mur NW reste privé dans `Walls/NW.lean`), aucun impact i18n.

Les 8 hypothèses structurelles `hn*_l`/`hn*_w` (niveau `k+1` et `wf` des quatre
nœuds de recombinaison) sont **porteuses** : le bloc de réfutation de
`Walls/NW.lean` les a imposées en deux temps — forme libre pré-c.92 réfutée, puis
forme bornée c.92 sans hypothèses structurelles réfutée
(`p4_nw_overlap_wall_c92_counterexample`, contre-exemple trouvé par le prover
multi-agent, BG run DEMO 63). Elles ne s'affaiblissent jamais. Les hypothèses
`hcc*` (`centralCorrect n_i (k-1)`) sont désormais **gratuites** par la tranche 18
(`centralCorrect_free_of_wf`) dès que les nœuds sont wf de niveau `k+1` : au fond,
le mur n'exige que la géométrie. -/

/-- **Mur NW (restitution publique de `p4_nw_overlap_wall`).** Sur la boîte
    Chebyshev de rayon `2^(k-1)` autour d'un point `p` de la fenêtre centrale
    `[2^k, 2^k + 2^((k-1)+1))²`, la trajectoire de référence du supernœud
    16-cellules (une génération `2^(k-1)`) coïncide avec la recombinaison seconde
    vague `(node R1 R2 R4 R5).toGrid`, lue translatée de `(-2^(k-1), -2^(k-1))`.
    Énoncé et preuve copiés fidèlement du mur privé `p4_nw_overlap_wall`
    (`Walls/NW.lean`), restitués en public sous le toit du fragment pour
    l'assemblage P4 : fenêtre → quadrant (`p4_nw_parent_agree_n*`) → localité
    Chebyshev (`evolve_box_agree_local`) sur le nœud de recombinaison du
    quadrant → caractérisation `p4_nw_rside_char_*` du supernœud résultat. -/
theorem wall_nw_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R1 R2 R4 R5 : MacroCell)
    (hR1 : R1 = hashlifeResultAux (k + 1) (node nw_nw nw_ne nw_sw nw_se))
    (hR2 : R2 = hashlifeResultAux (k + 1) (node nw_ne ne_nw nw_se ne_sw))
    (hR4 : R4 = hashlifeResultAux (k + 1) (node nw_sw nw_se sw_nw sw_ne))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hR1_l : R1.level = k) (hR2_l : R2.level = k)
    (hR4_l : R4.level = k) (hR5_l : R5.level = k)
    (p : Int × Int)
    (hp : (2^k : Int) ≤ p.1 ∧ p.1 < (2^k : Int) + 2^((k - 1) + 1) ∧
          (2^k : Int) ≤ p.2 ∧ p.2 < (2^k : Int) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R1 R2 R4 R5).toGrid (0, 0))
            (q.1 - (2^(k - 1) : Int), q.2 - (2^(k - 1) : Int)) := by
  have hcc1 : centralCorrect (node nw_nw nw_ne nw_sw nw_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn1_w (by rw [hn1_l]; omega)
  have hcc2 : centralCorrect (node nw_ne ne_nw nw_se ne_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn2_w (by rw [hn2_l]; omega)
  have hcc4 : centralCorrect (node nw_sw nw_se sw_nw sw_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn4_w (by rw [hn4_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  -- Assemblage (étapes 3-5 du plan c.94) : fenêtre → quadrant → localité
  -- Chebyshev (`evolve_box_agree_local`) sur le nœud de recombinaison du
  -- quadrant → caractérisation `p4_nw_rside_char_*` du supernœud résultat.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int)
  · -- Quadrant NW : `n1`, non translaté.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive ((node nw_nw nw_ne nw_sw nw_se).toGrid (0, 0)) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      exact p4_nw_parent_agree_n1 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant NE : `n2`, translaté `(0, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int))
              ((node nw_ne ne_nw nw_se ne_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n2 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SW : `n4`, translaté `(2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (0 : Int))
              ((node nw_sw nw_se sw_nw sw_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n4 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn4_l hn4_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SE : `n5`, translaté `(2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R1 R2 R4 R5 hR1 hR2 hR4 hR5 hR1_l
        hcc1 hcc2 hcc4 hcc5 (q.1 - (2 ^ (k - 1) : Int), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ### Tranche 21 — restitution publique du mur NE (`wall_ne_agreement`)

Deuxième mur restitué. Le mur NE (`Walls/NE.lean:25`, miroir du NW) couvre le
supercell `node R2 R3 R5 R6` ancré à `(2^(k-1), 2^k + 2^(k-1))` dans le parent.
Trois écarts avec le mur NW, tous portés par l'énoncé :

* la fenêtre est décalée sur la **seconde** coordonnée (`2^k + 2^k` au lieu de
  `2^k`), et la conclusion translatée de `(2^(k-1), 2^k + 2^(k-1))` ;
* l'ensemble structurel s'élargit à **`{n1..n7}`** (14 hypothèses au lieu de
  8) : `n1`, `n4` et `n7` n'ont pas de `hcc` — ils sont purement structurels,
  requis par les exclusions de bornes des lemmes d'accord parent ;
* le centre `n5` est **le même nœud que le mur NW** : `p4_nw_parent_agree_n5`
  est réutilisé tel quel, et les quatre caractérisations `p4_nw_rside_char_*`
  restent paramétriques (appliquées à `R2 R3 R5 R6`).

Seuls `n3` (enfant NE du parent) et `n6` sont neufs côté briques d'accord :
`p4_ne_parent_agree_n3` (Foundation.lean:3453) et `p4_ne_parent_agree_n6`
(:3491), toutes deux publiques. Énoncé et preuve sont la copie fidèle du mur
original ; aucune déprivatisation par cette tranche (le mur NE reste privé dans
`Walls/NE.lean`), aucun impact i18n. -/

set_option maxHeartbeats 4000000 in
/-- **Mur NE (restitution publique de `p4_ne_overlap_wall`).** Sur la boîte
    Chebyshev de rayon `2^(k-1)` autour d'un point `p` de la fenêtre centrale
    décalée `[2^k, 2^k + 2^((k-1)+1)) × [2·2^k, 2·2^k + 2^((k-1)+1))`, la
    trajectoire de référence du supernœud 16-cellules (une génération
    `2^(k-1)`) coïncide avec la recombinaison seconde vague
    `(node R2 R3 R5 R6).toGrid`, lue translatée de
    `(-2^(k-1), -(2^k + 2^(k-1)))`. Copie fidèle du mur privé
    `p4_ne_overlap_wall` (`Walls/NE.lean`), en public sous le toit du
    fragment pour l'assemblage P4 : fenêtre → quadrant (n2 réutilisé du mur
    NW, n3 nouveau, n5 centre partagé, n6 nouveau) → localité Chebyshev →
    caractérisation `p4_nw_rside_char_*` paramétrique du supernœud
    résultat. -/
theorem wall_ne_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R2 R3 R5 R6 : MacroCell)
    (hR2 : R2 = hashlifeResultAux (k + 1) (node nw_ne ne_nw nw_se ne_sw))
    (hR3 : R3 = hashlifeResultAux (k + 1) (node ne_nw ne_ne ne_sw ne_se))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR6 : R6 = hashlifeResultAux (k + 1) (node ne_sw ne_se se_nw se_ne))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn6_l : (node ne_sw ne_se se_nw se_ne).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn6_w : (node ne_sw ne_se se_nw se_ne).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hR2_l : R2.level = k) (hR3_l : R3.level = k)
    (hR5_l : R5.level = k) (hR6_l : R6.level = k)
    (p : Int × Int)
    (hp : (2^k : Int) ≤ p.1 ∧ p.1 < (2^k : Int) + 2^((k - 1) + 1) ∧
          ((2^k + (2^k : Int))) ≤ p.2 ∧
          p.2 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R2 R3 R5 R6).toGrid (0, 0))
            (q.1 - (2^(k - 1) : Int), q.2 - ((2^k : Int) + (2^(k - 1) : Int))) := by
  have hcc2 : centralCorrect (node nw_ne ne_nw nw_se ne_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn2_w (by rw [hn2_l]; omega)
  have hcc3 : centralCorrect (node ne_nw ne_ne ne_sw ne_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn3_w (by rw [hn3_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc6 : centralCorrect (node ne_sw ne_se se_nw se_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn6_w (by rw [hn6_l]; omega)
  -- Assemblage miroir du mur NW : fenêtre → quadrant → localité Chebyshev
  -- (`evolve_box_agree_local`) sur le nœud de recombinaison du quadrant →
  -- caractérisation `p4_nw_rside_char_*` (paramétrique) du supernœud résultat.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int)
  · -- Quadrant NO du supercell : `n2`, translaté `(0, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int))
              ((node nw_ne ne_nw nw_se ne_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n2 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant NE du supercell : `n3` (l'enfant NE du parent), translaté `(0, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((0 : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_nw ne_ne ne_sw ne_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n3 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - (2 ^ (k - 1) : Int) ∧ q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SO du supercell : `n5` (nœud centre, PARTAGÉ avec le mur NW),
    -- translaté `(2^k, 2^k)`. Réutilisation directe de `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SE du supercell : `n6`, translaté `(2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_sw ne_se se_nw se_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n6 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn6_l hn6_w hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - (2 ^ (k - 1) : Int) ∧
        q.1 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R2 R3 R5 R6 hR2 hR3 hR5 hR6 hR2_l
        hcc2 hcc3 hcc5 hcc6
        (q.1 - (2 ^ (k - 1) : Int), q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ### Tranche 22 — restitution publique du mur SE (`wall_se_agreement`)

Troisième mur restitué, en miroir **diagonal** de NW (indices `{5,6,8,9}`). Le mur SE
(`Walls/SE/Overlap.lean`, miroir de NW par réflexion diagonale) couvre le supercell
`node R5 R6 R8 R9` ancré à `(2^k + 2^(k-1), 2^k + 2^(k-1))` dans le parent :
la fenêtre est décalée sur les **deux** coordonnées et la conclusion translatée
d'autant.

Deux écarts avec les murs NW/NE :

* l'ensemble structurel compte **16 hypothèses `{n1..n8}`** — chaque quadrant du
  supercell est un nœud distinct de la couronne, `n7` et `n8` n'étant atteints que
  par les quadrants SO/SE ;
* trois des quatre briques de quadrant sont **publiques** (`p4_nw_parent_agree_n5`,
  `p4_ne_parent_agree_n6`, `p4_sw_parent_agree_n8`), et la quatrième
  (`p4_se_parent_agree_n9`) l'est devenue : restée privée dans l'agrégat d'origine
  jusqu'au découpage #23234, qui la rend publique dans `Walls/SE/Basic.lean`. La
  tranche la restitue néanmoins, sous le nom `se_parent_agree_n9`, avant le mur —
  écrit à l'époque où elle était privée et conservé depuis — ses quatre briques
  (`p4_bool_eq_of_iff`, `isAlive_true_iff_mem_local`, `mem_toGrid_node`,
  `p4_mem_toGrid_lt`) sont publiques dans `Foundation`.

Énoncés et preuves sont les copies fidèles des originaux ; cette tranche ne
déprivatise aucun mur de `Walls/` (la déprivatisation des cinq théorèmes SE est le
fait du découpage #23234, dans `Walls/SE/`), aucun impact i18n. -/

/-- **Accord parent / `n9` (restitution publique de `p4_se_parent_agree_n9`).**
    Sur le quadrant SE du parent trois-fois-paddé (`[2·2^k, 4·2^k)²`), l'état
    lu dans la grille du parent coïncide avec `n9` translaté de `(2·2^k, 2·2^k)`.
    `n9 = node se_nw se_ne se_sw se_se` est l'enfant SE du parent lui-même : une
    seule décomposition, les trois autres quadrants s'excluent par bornes. -/
theorem se_parent_agree_n9 (k : Nat)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
      sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (x : Int × Int)
    (hx : (2 ^ k : Int) + (2 ^ k : Int) ≤ x.1 ∧
          x.1 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) ∧
          (2 ^ k : Int) + (2 ^ k : Int) ≤ x.2 ∧
          x.2 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int)) :
    isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
        (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) x
      = isAlive ((node se_nw se_ne se_sw se_se).toGrid
          ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))) x := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  apply p4_bool_eq_of_iff
  rw [isAlive_true_iff_mem_local, isAlive_true_iff_mem_local]
  have hBB : (2 ^ (k + 1) : Int) = (2 ^ k : Int) + (2 ^ k : Int) := by
    rw [pow_succ]; ring
  rw [mem_toGrid_node (nw := node nw_nw nw_ne nw_sw nw_se), hn1_l, hBB]
  simp only [Int.zero_add, Int.add_zero]
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn1_w h
      rw [hn1_l, hBB] at hr
      exfalso; omega
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn3_w h
      rw [hn3_l, hBB] at hr
      exfalso; omega
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_lt _ _ _ x hn7_w h
      rw [hn7_l, hBB] at hc
      exfalso; omega
    · exact h
  · intro h
    exact Or.inr (Or.inr (Or.inr h))

set_option maxHeartbeats 4000000 in
/-- **Mur SE (restitution publique de `p4_se_overlap_wall`).** Sur la boîte
    Chebyshev de rayon `2^(k-1)` autour d'un point `p` de la fenêtre SE
    `[2·2^k, 2·2^k + 2^((k-1)+1))²`, la trajectoire de référence du supernœud
    16-cellules (une génération `2^(k-1)`) coïncide avec la recombinaison
    seconde vague `(node R5 R6 R8 R9).toGrid`, lue translatée de
    `(-(2^k + 2^(k-1)), -(2^k + 2^(k-1)))`. Copie fidèle du mur
    `p4_se_overlap_wall` (public depuis le découpage #23234, dans
    `Walls/SE/Overlap.lean`), restituée en public sous le toit du fragment
    pour l'assemblage P4 : fenêtre → quadrant (n5 réutilisé du mur NW, n6 du mur
    NE, n8 du mur SW, n9 restitué ci-dessus) → localité Chebyshev →
    caractérisation `p4_nw_rside_char_*` paramétrique du supernœud résultat. -/
theorem wall_se_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R5 R6 R8 R9 : MacroCell)
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR6 : R6 = hashlifeResultAux (k + 1) (node ne_sw ne_se se_nw se_ne))
    (hR8 : R8 = hashlifeResultAux (k + 1) (node sw_ne se_nw sw_se se_sw))
    (hR9 : R9 = hashlifeResultAux (k + 1) (node se_nw se_ne se_sw se_se))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn6_l : (node ne_sw ne_se se_nw se_ne).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn8_l : (node sw_ne se_nw sw_se se_sw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn6_w : (node ne_sw ne_se se_nw se_ne).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hn8_w : (node sw_ne se_nw sw_se se_sw).wf = true)
    (hcc9 : centralCorrect (node se_nw se_ne se_sw se_se) (k - 1))
    (hR5_l : R5.level = k) (hR6_l : R6.level = k)
    (hR8_l : R8.level = k) (hR9_l : R9.level = k)
    (p : Int × Int)
    (hp : ((2^k + (2^k : Int))) ≤ p.1 ∧
          p.1 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1) ∧
          ((2^k + (2^k : Int))) ≤ p.2 ∧
          p.2 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R5 R6 R8 R9).toGrid (0, 0))
            (q.1 - ((2^k : Int) + (2^(k - 1) : Int)),
             q.2 - ((2^k : Int) + (2^(k - 1) : Int))) := by
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc6 : centralCorrect (node ne_sw ne_se se_nw se_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn6_w (by rw [hn6_l]; omega)
  have hcc8 : centralCorrect (node sw_ne se_nw sw_se se_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn8_w (by rw [hn8_l]; omega)
  -- Même assemblage que les murs NW/NE, avec le décalage diagonal de la fenêtre.
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int)
  · -- Quadrant NO du supercell : `n5` (nœud centre, PARTAGÉ avec les autres
    -- murs), translaté `(2^k, 2^k)`. Réutilisation de `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant NE du supercell : `n6`, translaté `(2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node ne_sw ne_se se_nw se_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_ne_parent_agree_n6 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn6_l hn6_w hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SO du supercell : `n8`, translaté `(2·2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int))
              ((node sw_ne se_nw sw_se se_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_sw_parent_agree_n8 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w hn8_l hn8_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SE du supercell : `n9` (l'enfant SE du parent), translaté
    -- `(2·2^k, 2·2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int) + (2 ^ k : Int))
              ((node se_nw se_ne se_sw se_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact se_parent_agree_n9 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R5 R6 R8 R9 hR5 hR6 hR8 hR9 hR5_l
        hcc5 hcc6 hcc8 hcc9
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)),
         q.2 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int))) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ## L3 classe `T = 1` — hcap des natures mortes (tranche 3, étape 4)

Premier maillon L3 **entièrement clos** : pour la classe des natures mortes
(`evolve 1 g = g`, point fixe de `step`), l'hypothèse `hcap` de la réduction L2
est établie de bout en bout — la trajectoire est constante, la reconstruction
est constante, et le saut est capturé par `jumpCapturedF_of_still_life`. Le
chaînage : round-trip ÉGALITÉ de la reconstruction pour grilles canoniques
(`Canonical.ext`, rigidité des listes triées-dédupliquées) → transport du point
fixe à l'origine via `toGrid_shift_grid`/`evolve_shift` → capture. -/

/-- **Round-trip ÉGALITÉ de la reconstruction (grilles canoniques).**
    La forme générale du docstring de `gridToMacroCellWithOffset` — jusqu'ici
    établie seulement au niveau des membres
    (`mem_toGrid_gridToMacroCellWithOffset`, MacroCell L857) — se renforce en
    **égalité de listes** dès que `g` est canonique : les deux grilles sont
    canoniques (`toGrid` est une image `sortDedup`, `g` l'est par hypothèse)
    et ont les mêmes membres, donc sont égales par rigidité
    (`Canonical.ext`). C'est le pont members→égalité qui manquait pour
    transporter des équivalences de point fixe (des `Prop` d'égalité) à
    travers la reconstruction. -/
theorem toGrid_gridToMacroCellWithOffset_eq (g : Grid) (hg : Canonical g) :
    (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1 = g :=
  Canonical.ext (canonical_sortDedup _) hg (fun p => mem_toGrid_gridToMacroCellWithOffset g p)

/-- **Transport du point fixe à la reconstruction (rendue à l'origine).**
    Si `g` est une nature morte canonique, alors la MacroCell reconstruite
    rendue à l'origine `(gridToMacroCellWithOffset g).2.toGrid (0, 0)` est
    elle-même un point fixe de `evolve 1` : la navette `toGrid_shift_grid`
    ramène l'origine à un shift de la grille cadrée, `evolve_shift` fait
    commuter le shift avec `evolve`, `evolve_congr` transporte l'évolution au
    cadre de `g` (même membres), et le round-trip ÉGALITÉ referme la boucle.
    C'est l'hypothèse `hfix` exacte qu'exige `jumpCapturedF_of_still_life`
    sur la reconstruction — désormais disponible pour la classe `T = 1`. -/
theorem still_life_fix_toGrid_zero (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) :
    evolve 1 ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = (gridToMacroCellWithOffset g).2.toGrid (0, 0) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hfix]

/-- **hcap de la classe `T = 1` (natures mortes) — la capture de la
    reconstruction.** Pour toute nature morte `g` (canonique ou vide), la
    MacroCell reconstruite satisfait le prédicat de saut : c'est l'hypothèse
    de capture que la réduction L2 consomme, établie pour la classe entière.
    Cas non vide : `jumpCapturedF_of_still_life` consomme les trois hypothèses
    désormais disponibles — wf (`buildFromGrid_wf`), niveau (la borne
    n-aware : `2 < 2^lvl` dès `g ≠ []`, donc `1 ≤ lvl`) et point fixe
    (`still_life_fix_toGrid_zero`). Cas vide : la reconstruction est une
    feuille morte de niveau 0, la grille paddée est vide, et `List.all` sur
    `[]` est trivialement vrai — décidé par le noyau. -/
theorem jumpCapturedF_reconstruction_of_still_life (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · apply jumpCapturedF_of_still_life _ ?_ ?_ ?_
    · unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    · have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    · exact still_life_fix_toGrid_zero g hg hfix

/-- **hcap des natures mortes, trajectoire complète.** Pour toute nature
    morte `g`, **tout** instant `t` (a fortiori tout `t ≤ 2^k`) : la
    trajectoire est constante (`evolve t g = g`, période 1 répétée via
    `evolve_mulF_of_period`), donc la reconstruction le long de la trajectoire
    est l'objet constant `gridToMacroCellWithOffset g`, dont le saut est
    capturé. Avec le corollaire d'assemblage ci-dessous, c'est le **premier
    maillon L3 entièrement prouvé** de la décomposition P4.4 : relever une
    classe de motifs en l'hypothèse `hcap` de la machine N, sans aucun sorry. -/
theorem hcap_of_still_life (g : Grid) (hg : Canonical g)
    (hfix : evolve 1 g = g) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  have hself : evolve t g = g := by
    have hmul := evolve_mulF_of_period g hfix t
    rwa [Nat.mul_one] at hmul
  rw [hself]
  exact jumpCapturedF_reconstruction_of_still_life g hg hfix

/-- **L3 clos pour la classe `T = 1` : correction Hashlife des natures
    mortes.** Corollaire d'assemblage — le premier cas de la décomposition
    P4.4 où le maillon L3 (relever une classe de motifs en `hcap`) est
    **entièrement prouvé** : pour toute MacroCell dont la grille rendue à
    l'origine est une nature morte, l'égalité globale `hashlife_correctN`
    s'applique à tout horizon `2^k` sous `centralCorrect`. Il ne reste que
    L4 (l'égalité restreinte `centralCorrect` elle-même), qui vit dans
    l'hypothèse — exactement la cloison annoncée par la réduction L2. -/
theorem hashlife_correct_margin_of_still_life (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hfix : evolve 1 (c.toGrid (0, 0)) = c.toGrid (0, 0)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_still_life _ (canonical_sortDedup _) hfix t)

/-! ## L3 géométrie — bornes de la boîte et niveau de la reconstruction (tranche 3, étape 5)

Le scoping 3-(c) (c.5551298160) identifie la jambe « géométrie » de L3 : au niveau
adaptatif, la fenêtre `[2^lvl, 3·2^lvl)` doit absorber la boîte du corridor. Deux
briques se posent : (i) les **bornes de la boîte englobante** d'une grille dont le
support est contraint — `gridRowMin` est minorée, `gridRowMax` est majorée (et
colonnes) ; (ii) la **borne de niveau** de la reconstruction
`gridToMacroCellWithOffset g` en fonction de la boîte. Ce sont les prémisses
géométriques pour la capture au niveau adaptatif. -/

/-- **Aide : un `foldl` de `max` (via `proj`) reste strictement sous `b`** si le
    seed et chaque élément le sont. Induction directe sur la liste (invariant du
    `max`). -/
theorem foldl_proj_max_lt_of_mem_lt (ps : Grid) (proj : Int × Int → Int)
    (acc : Int) (b : Int) (hb : acc < b)
    (h₀ : ∀ q, q ∈ ps → proj q < b) :
    ps.foldl (fun m q => max m (proj q)) acc < b := by
  induction ps generalizing acc with
  | nil => simpa using hb
  | cons q qs ih =>
    have hq : proj q < b := h₀ q (by simp)
    have hb' : max acc (proj q) < b := max_lt_iff.mpr ⟨hb, hq⟩
    exact ih _ hb' (fun r hr => h₀ r (List.mem_cons_of_mem q hr))

/-- **Borne inférieure de `gridRowMin` par une boîte.** Si toute cellule de `g`
    vérifie `a ≤ p.1`, alors `a ≤ gridRowMin g` : le minimum des lignes est une des
    lignes de `g` (`foldl_proj_min_attained`), donc il hérite de la borne. La
    grille doit être non vide : sur la grille vide, `gridRowMin` vaut `0` par
    défaut et la borne serait fausse. -/
theorem gridRowMin_lower_bound (g : Grid) (a : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → a ≤ p.1) :
    a ≤ gridRowMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMin]
    rcases foldl_proj_min_attained ps (·.1) p₀.1 with hcase | ⟨p, hp, hval⟩
    · rw [hcase]
      exact h₀ p₀ (by simp)
    · rw [hval]
      exact h₀ p (List.mem_cons_of_mem p₀ hp)

/-- **Borne supérieure de `gridRowMax` par une boîte.** Si toute cellule de `g`
    vérifie `p.1 < b`, alors `gridRowMax g < b` : le maximum des lignes hérite de
    la borne (invariant du `foldl` de `max`). -/
theorem gridRowMax_upper_bound (g : Grid) (b : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → p.1 < b) :
    gridRowMax g < b := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMax]
    exact foldl_proj_max_lt_of_mem_lt ps (·.1) p₀.1 b (h₀ p₀ (by simp))
      (fun q hq => h₀ q (List.mem_cons_of_mem p₀ hq))

/-- **Borne inférieure de `gridColMin` par une boîte** (miroir colonne de
    `gridRowMin_lower_bound`). -/
theorem gridColMin_lower_bound (g : Grid) (a : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → a ≤ p.2) :
    a ≤ gridColMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMin]
    rcases foldl_proj_min_attained ps (·.2) p₀.2 with hcase | ⟨p, hp, hval⟩
    · rw [hcase]
      exact h₀ p₀ (by simp)
    · rw [hval]
      exact h₀ p (List.mem_cons_of_mem p₀ hp)

/-- **Borne supérieure de `gridColMax` par une boîte** (miroir colonne de
    `gridRowMax_upper_bound`). -/
theorem gridColMax_upper_bound (g : Grid) (b : Int) (hg : g ≠ [])
    (h₀ : ∀ p, p ∈ g → p.2 < b) :
    gridColMax g < b := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMax]
    exact foldl_proj_max_lt_of_mem_lt ps (·.2) p₀.2 b (h₀ p₀ (by simp))
      (fun q hq => h₀ q (List.mem_cons_of_mem p₀ hq))

/-- **Monotonie de `ceilLog2`.** Le plafond log₂ est une fonction croissante :
    `a ≤ b ⟹ ceilLog2 a ≤ ceilLog2 b`. Se déduit de `Nat.log_mono_right`
    (monotonie de `log` en son argument), après le split du `if k ≤ 1`. -/
theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) :
    MacroCell.ceilLog2 a ≤ MacroCell.ceilLog2 b := by
  by_cases hb1 : b ≤ 1
  · have ha1 : a ≤ 1 := le_trans hab hb1
    simp only [MacroCell.ceilLog2, hb1, ha1, reduceIte]
    omega
  · by_cases ha1 : a ≤ 1
    · simp only [MacroCell.ceilLog2, ha1, reduceIte]
      exact Nat.zero_le _
    · simp only [MacroCell.ceilLog2, hb1, ha1, reduceIte]
      have hlog : Nat.log 2 (a - 1) ≤ Nat.log 2 (b - 1) :=
        Nat.log_mono_right (by omega)
      omega

/-- **Borne de niveau de la reconstruction (jambe « géométrie » de L3).** Si le
    support de `g` tient dans la boîte `[a,b)` (au sens
    `a.1 ≤ p.1 ∧ p.1 < b.1` et idem colonne), alors le niveau de la
    reconstruction `gridToMacroCellWithOffset g` est borné par `ceilLog2` de la
    dimension de la boîte plus le rembourrage fixe `5` de `gridFrame`. Preuve :
    `gridRowMin`/`gridColMin` sont minorées et `gridRowMax`/`gridColMax` majorées
    par la boîte, donc la hauteur/largeur du cadre (`+5`) reste sous la dimension
    de la boîte `+5`, et `ceilLog2` est monotone. -/
theorem gridToMacroCellWithOffset_level_le_of_box (g : Grid) (a b : Int × Int)
    (h₀ : ∀ p, p ∈ g → a.1 ≤ p.1 ∧ p.1 < b.1 ∧ a.2 ≤ p.2 ∧ p.2 < b.2) :
    (gridToMacroCellWithOffset g).2.level ≤
      MacroCell.ceilLog2 (max (b.1 - a.1 + 5).toNat (b.2 - a.2 + 5).toNat) := by
  by_cases hg : g = []
  · subst hg
    simp only [gridToMacroCellWithOffset, gridFrame]
    rw [MacroCell.level_buildFromGrid]
    exact Nat.zero_le _
  · cases g with
    | nil => exact absurd rfl hg
    | cons p₀ ps =>
      have hne : p₀ :: ps ≠ [] := List.cons_ne_nil p₀ ps
      have hrowmin : a.1 ≤ gridRowMin (p₀ :: ps) :=
        gridRowMin_lower_bound _ a.1 hne (fun p hp => (h₀ p hp).1)
      have hrowmax : gridRowMax (p₀ :: ps) < b.1 :=
        gridRowMax_upper_bound _ b.1 hne (fun p hp => (h₀ p hp).2.1)
      have hcolmin : a.2 ≤ gridColMin (p₀ :: ps) :=
        gridColMin_lower_bound _ a.2 hne (fun p hp => (h₀ p hp).2.2.1)
      have hcolmax : gridColMax (p₀ :: ps) < b.2 :=
        gridColMax_upper_bound _ b.2 hne (fun p hp => (h₀ p hp).2.2.2)
      have hside_le : max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
          ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat) ≤
          max (b.1 - a.1 + 5).toNat (b.2 - a.2 + 5).toNat := by
        apply max_le_max
        · exact Int.toNat_le_toNat (by omega)
        · exact Int.toNat_le_toNat (by omega)
      simp only [gridToMacroCellWithOffset]
      rw [MacroCell.level_buildFromGrid]
      show MacroCell.ceilLog2
          (max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
               ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) ≤ _
      exact ceilLog2_mono hside_le

/-- **Niveau de la reconstruction minoré par l'étendue spatiale.** Si deux
    cellules de `g` sont à distance de Chebyshev au moins `2 ^ i`, la
    reconstruction `gridToMacroCellWithOffset g` a un niveau au moins `i` : la
    coordonnée dominante étale la boîte englobante sur `2 ^ i`, le côté du
    cadre (`étendue + 5` de rembourrage) dépasse strictement `2 ^ i`, et
    `2 ^ ceilLog2 ≥ côté` (`ceilLog2_spec`) interdit un niveau plus bas. C'est
    le pendant exact de `gridToMacroCellWithOffset_level_le_of_box` (borne
    supérieure) : ensemble, les deux bornent le niveau de la reconstruction
    par la géométrie du support, aux deux bouts. -/
theorem gridToMacroCellWithOffset_level_ge_of_span (g : Grid) (i : Nat)
    (p q : Int × Int) (hp : p ∈ g) (hq : q ∈ g)
    (hspan : 2 ^ i ≤ chebDist p q) :
    i ≤ (gridToMacroCellWithOffset g).2.level := by
  unfold chebDist at hspan
  have hcast : ((2 ^ i : Nat) : Int) ≤
      max (Int.natAbs (q.1 - p.1)) (Int.natAbs (q.2 - p.2)) := by
    exact_mod_cast hspan
  cases g with
  | nil => exact absurd hp (by simp)
  | cons p₀ ps =>
    have hrmin_p : gridRowMin (p₀ :: ps) ≤ p.1 := gridRowMin_le_of_mem _ p hp
    have hrmin_q : gridRowMin (p₀ :: ps) ≤ q.1 := gridRowMin_le_of_mem _ q hq
    have hrmax_p : p.1 ≤ gridRowMax (p₀ :: ps) := le_gridRowMax_of_mem _ p hp
    have hrmax_q : q.1 ≤ gridRowMax (p₀ :: ps) := le_gridRowMax_of_mem _ q hq
    have hcmin_p : gridColMin (p₀ :: ps) ≤ p.2 := gridColMin_le_of_mem _ p hp
    have hcmin_q : gridColMin (p₀ :: ps) ≤ q.2 := gridColMin_le_of_mem _ q hq
    have hcmax_p : p.2 ≤ gridColMax (p₀ :: ps) := le_gridColMax_of_mem _ p hp
    have hcmax_q : q.2 ≤ gridColMax (p₀ :: ps) := le_gridColMax_of_mem _ q hq
    have hrowabs : Int.natAbs (q.1 - p.1) = q.1 - p.1 ∨
        Int.natAbs (q.1 - p.1) = p.1 - q.1 := by
      rcases le_or_gt p.1 q.1 with h | h
      · exact Or.inl (Int.natAbs_of_nonneg (by omega))
      · exact Or.inr (by
          rw [show q.1 - p.1 = -(p.1 - q.1) by ring, Int.natAbs_neg]
          exact Int.natAbs_of_nonneg (by omega))
    have hcolabs : Int.natAbs (q.2 - p.2) = q.2 - p.2 ∨
        Int.natAbs (q.2 - p.2) = p.2 - q.2 := by
      rcases le_or_gt p.2 q.2 with h | h
      · exact Or.inl (Int.natAbs_of_nonneg (by omega))
      · exact Or.inr (by
          rw [show q.2 - p.2 = -(p.2 - q.2) by ring, Int.natAbs_neg]
          exact Int.natAbs_of_nonneg (by omega))
    have hext : ((2 ^ i : Nat) : Int) ≤
        gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) ∨
        ((2 ^ i : Nat) : Int) ≤
        gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) := by
      rcases hrowabs with h1 | h1 <;> rcases hcolabs with h2 | h2 <;> omega
    -- Le côté du cadre (étendue dominante + 5) dépasse 2^i dans une branche.
    have hside : (2 ^ i) ≤ max
        ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
        ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat) := by
      rcases hext with hrow | hcol
      · refine Nat.le_trans ?_ (Nat.le_max_left _ _)
        have hnn : (0 : Int) ≤ gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5 := by omega
        have h5 : ((2 ^ i : Nat) : Int) ≤
            gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5 := by omega
        exact (Int.le_toNat hnn).mpr h5
      · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
        have hnn : (0 : Int) ≤ gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5 := by omega
        have h5 : ((2 ^ i : Nat) : Int) ≤
            gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5 := by omega
        exact (Int.le_toNat hnn).mpr h5
    simp only [gridToMacroCellWithOffset]
    rw [MacroCell.level_buildFromGrid]
    by_contra hlt
    push_neg at hlt
    have hpowlt : 2 ^ MacroCell.ceilLog2
        (max ((gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat)
             ((gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) < 2 ^ i :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    exact absurd (Nat.le_trans hside (MacroCell.ceilLog2_spec _)) (Nat.not_le.mpr hpowlt)

/-! ## L3 classe périodique `T ∣ 2^k` — hcap des oscillateurs (tranche 3, étape 6)

Deuxième maillon L3 **entièrement clos** : la généralisation de la chaîne
`T = 1` aux oscillateurs de période `T > 1` à période dyadique. L'orbite
n'est plus constante — `evolve t g` parcourt les `T` phases — donc la
capture se prouve **phase par phase** : chaque phase `evolve r g` (`r < T`)
est elle-même un point fixe de `evolve T` (`evolve_phase_fix`), la
trajectoire se réduit au résidu modulo `T` (`evolve_mod_period`), et le
schéma round-trip → point fixe transporté s'applique à chaque phase
canonique. La prémisse géométrique `T ∣ 2^level` de
`jumpCapturedF_of_period_divides` est portée **explicitement** : c'est une
contrainte réelle sur le niveau de la reconstruction de chaque phase (le
niveau doit atteindre `log₂ T`), pas une conséquence — la borne de niveau
supérieure du côté `gridFrame` (étape 5) est ce qui la rend calculable. -/

/-- **Chaque phase est un point fixe de `evolve T`.** Si `g` est
    `T`-périodique, toute phase `evolve r g` l'est aussi : l'évolution
    commute à elle-même (`evolve_add`), donc `evolve T (evolve r g)
    = evolve r (evolve T g) = evolve r g`. C'est l'hypothèse `hper` exacte
    qu'exige la capture au niveau de chaque phase. -/
theorem evolve_phase_fix {T : Nat} (g : Grid)
    (hper : evolve T g = g) (r : Nat) :
    evolve T (evolve r g) = evolve r g := by
  rw [← evolve_add, Nat.add_comm T r, evolve_add, hper]

/-- **Réduction de la trajectoire au résidu modulo `T`.** Pour un motif
    `T`-périodique, la trajectoire entière se replie sur ses `T` phases :
    `evolve t g = evolve (t % T) g` — le quotient `t / T` de périodes
    complètes disparaît par point fixe. C'est ce qui borne le travail de la
    capture de « tout `t ≤ 2^k` » à « chacune des `T` phases ». -/
theorem evolve_mod_period {T : Nat} (g : Grid)
    (hper : evolve T g = g) (t : Nat) :
    evolve t g = evolve (t % T) g := by
  have hsplit : t = T * (t / T) + t % T := (Nat.div_add_mod t T).symm
  conv_lhs => rw [hsplit, evolve_add, Nat.mul_comm]
  exact evolve_mulF_of_period _ (evolve_phase_fix g hper _) _

/-- **Transport du point fixe de période `T` à la reconstruction (rendue à
    l'origine).** L'analogue exact de `still_life_fix_toGrid_zero` pour la
    période `T` : si `g` est canonique et `T`-périodique, la MacroCell
    reconstruite rendue à l'origine est elle-même un point fixe de
    `evolve T` — navette `toGrid_shift_grid`, commutation `evolve_shift`,
    round-trip ÉGALITÉ, point fixe. -/
theorem periodic_fix_toGrid_zero (g : Grid) (hg : Canonical g) {T : Nat}
    (hper : evolve T g = g) :
    evolve T ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = (gridToMacroCellWithOffset g).2.toGrid (0, 0) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hper]

/-- **Tranche 8a — capture des oscillateurs de période arbitraire.** Généralisation
    de `jumpCapturedF_of_period_divides` : la divisibilité `T ∣ 2^c.level` n'y
    servait qu'à fabriquer `hself` (« le saut de horizon `2^c.level` retombe sur le
    motif »), ce qui exclut de facto toute période non dyadique — un oscillateur de
    période minimale `T` impair ne satisfait jamais `evolve (2^ℓ) g = g`. Ici la
    retombée exacte est remplacée par le repli modulo (`evolve_mod_period` : le
    saut atterrit sur la phase `2^c.level % T`), et la seule contrepartie demandée
    est **spatiale** : chaque phase de l'orbite tient dans la boîte de la phase de
    départ (`hwin`, bornes `[0, 2^c.level)²` au cadrage origine — exactement ce que
    `cellWfF_toGrid_bounds` donne pour la phase elle-même). La géométrie
    `padCenter2` et la queue arithmétique sont inchangées : une phase dans la boîte
    décalée de `3·2^(c.level-1)` reste dans la fenêtre centrale
    `[2^c.level, 2^c.level + 2^(c.level+1))²`. `T = 1` (nature morte) et le cas
    dyadique restent des instances : `hwin` y est trivialement la boîte de la
    phase. -/
theorem jumpCapturedF_of_period_mod (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hwin : ∀ i, i < T → ∀ p ∈ evolve i (c.toGrid (0, 0)),
      (0 : Int) ≤ p.1 ∧ p.1 < (2 ^ c.level : Int) ∧
        (0 : Int) ≤ p.2 ∧ p.2 < (2 ^ c.level : Int)) :
    jumpCapturedF c = true := by
  have hr' : 2 ^ c.level % T < T := Nat.mod_lt _ hT0
  have hmod : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = evolve (2 ^ c.level % T) (c.toGrid (0, 0)) :=
    evolve_mod_period _ hper _
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int), (3 * 2 ^ (c.level - 1) : Int))
          (evolve (2 ^ c.level % T) (c.toGrid (0, 0))) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmod]
  rw [jumpCapturedF_iff]
  intro p hp
  rw [hfinal, mem_shift] at hp
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin _ hr' _ hp
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  omega

/-- **Capture de la reconstruction d'une phase périodique.** Pour toute
    phase canonique `g` d'un oscillateur `T`-périodique (`T > 1` a fortiori
    `0 < T`), dont le niveau de reconstruction divise l'horizon du saut
    (`T ∣ 2^level`), la reconstruction satisfait le prédicat de saut —
    c'est `jumpCapturedF_of_period_divides` consommé au niveau de la
    reconstruction, avec les trois hypothèses désormais disponibles : wf
    (`buildFromGrid_wf`), niveau (`1 ≤ lvl` dès `g ≠ []`, borne n-aware) et
    point fixe de période `T` (`periodic_fix_toGrid_zero`). Cas vide : la
    reconstruction est une feuille morte de niveau 0, décidée par le noyau. -/
theorem jumpCapturedF_reconstruction_of_period (g : Grid) (hg : Canonical g)
    {T : Nat} (hT0 : 0 < T) (hper : evolve T g = g)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset g).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    exact jumpCapturedF_of_period_divides _ hwf hlvl hT0
      (periodic_fix_toGrid_zero g hg hper) hdiv

/-- **hcap de la classe périodique, trajectoire complète.** Pour un
    oscillateur canonique de période `T > 1` dont **chaque phase** a un
    niveau de reconstruction divisible par `T` (au sens `T ∣ 2^level`), tout
    instant `t` (a fortiori tout `t ≤ 2^k`) est capturé : la trajectoire se
    réduit à la phase `t % T` (`evolve_mod_period`), la phase est canonique
    (`canonical_evolve_of_pos`, ou `g` lui-même pour la phase nulle),
    point fixe de `evolve T` (`evolve_phase_fix`), et sa reconstruction est
    capturée. La prémisse de divisibilité est finie : elle porte sur les `T`
    phases seulement, pas sur la trajectoire infinie. -/
theorem hcap_of_period (g : Grid) (hg : Canonical g) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T g = g)
    (hdiv : ∀ i, i < T →
      T ∣ 2 ^ (gridToMacroCellWithOffset (evolve i g)).2.level) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_mod_period g hper t]
  have hr : t % T < T := Nat.mod_lt _ hT0
  have hcan : Canonical (evolve (t % T) g) := by
    rcases Nat.eq_zero_or_pos (t % T) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  have hfix : evolve T (evolve (t % T) g) = evolve (t % T) g :=
    evolve_phase_fix g hper _
  exact jumpCapturedF_reconstruction_of_period _ hcan hT0 hfix (hdiv _ hr)

/-- **L3 clos pour la classe périodique `T ∣ 2^k` : correction Hashlife des
    oscillateurs.** Corollaire d'assemblage — le deuxième cas de la
    décomposition P4.4 où le maillon L3 est **entièrement prouvé** : pour
    toute MacroCell dont la grille rendue à l'origine est un oscillateur de
    période `T > 1` (chaque phase de niveau divisible), l'égalité globale
    `hashlife_correctN` s'applique à tout horizon `2^k` sous `centralCorrect`.
    La classe couvre les témoins multi-cycles du bestiaire (clignotant
    `T = 2`, crapaud `T = 2`, phare `T = 3` dès que `T ∣ 2^level`). -/
theorem hashlife_correct_margin_of_period (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hdiv : ∀ i, i < T →
      T ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period _ (canonical_sortDedup _) hT0 hper hdiv t)

/-! ## Tranche 8a/8b — chaîne relâchée pour périodes arbitraires

Miroir exact des trois maillons dyadiques ci-dessus, consommant
`jumpCapturedF_of_period_mod` : la divisibilité `T ∣ 2^level` y est remplacée
partout par la contrepartie spatiale « toute phase de l'orbite tient dans le
cadre de reconstruction de la phase de départ » — l'énoncé absolu
`[o, o + 2^level)²` où `o` est l'offset du cadre `gridToMacroCellWithOffset` —
qui se transporte au cadrage origine de la cellule par `evolve_shift` +
`mem_shift`. La phase de départ est automatiquement dans son propre cadre
(c'est celui construit sur sa boîte) ; l'hypothèse ne porte que sur les
`T - 1` autres phases. Ouvre la classe aux périodes non dyadiques (phare
`T = 3`, etc.) dès que le témoin vérifie le containment. -/

/-- **Tranche 8b — capture de la reconstruction, périodes arbitraires.**
    Variante de `jumpCapturedF_reconstruction_of_period` : la prémisse de
    divisibilité est remplacée par le containment des phases dans le cadre de
    reconstruction de `g` (coordonnées absolues). Le transport au cadrage
    origine de la cellule passe par `toGrid_shift_grid` + `evolve_shift`. -/
theorem jumpCapturedF_reconstruction_of_period_mod (g : Grid) (hg : Canonical g)
    {T : Nat} (hT0 : 0 < T) (hper : evolve T g = g)
    (hwin : ∀ i, i < T → ∀ p ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset g).1.1
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i, i < T → ∀ p ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (0 : Int) ≤ p.1 ∧ p.1 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
        (0 : Int) ≤ p.2 ∧ p.2 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
      intro i hi p hp
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hp
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin i hi _ hp
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_period_mod _ hwf hlvl hT0
      (periodic_fix_toGrid_zero g hg hper) hwin'

/-- **Tranche 8b — hcap de la classe périodique, périodes arbitraires.**
    Variante de `hcap_of_period` : chaque phase porte son cadre propre, et la
    prémisse demande que les `T` phases vivent dans le cadre de reconstruction
    de chacune — pour un oscillateur réel dont les phases se chevauchent, c'est
    le même voisinage borné décrit `T` fois. -/
theorem hcap_of_period_mod (g : Grid) (hg : Canonical g) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T g = g)
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_mod_period g hper t]
  have hr : t % T < T := Nat.mod_lt _ hT0
  have hcan : Canonical (evolve (t % T) g) := by
    rcases Nat.eq_zero_or_pos (t % T) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  have hfix : evolve T (evolve (t % T) g) = evolve (t % T) g :=
    evolve_phase_fix g hper _
  exact jumpCapturedF_reconstruction_of_period_mod _ hcan hT0 hfix (hwin _ hr)

/-- **Tranche 8b — L3 clos pour la classe périodique générale : correction
    Hashlife des oscillateurs de période arbitraire.** Corollaire d'assemblage
    miroir de `hashlife_correct_margin_of_period` : sous containment des phases
    (plus de divisibilité), l'égalité globale s'applique à tout horizon `2^k`
    sous `centralCorrect`. -/
theorem hashlife_correct_margin_of_period_mod (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hwin : ∀ r, r < T → ∀ i, i < T →
      ∀ p ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_mod _ (canonical_sortDedup _) hT0 hper hwin t)

/-! ### Témoin phare `T = 3` : le pulsar (tranche 8b, admission)

Premier témoin **non dyadique** admis par la chaîne relâchée : le pulsar
(`Conway.Life.Oscillators.pulsar`, 48 cellules, boîte 13×13). Puisque 3 ne
divise aucune puissance de 2, la chaîne dyadique `T ∣ 2^level` ne peut
structurellement pas l'admettre — seul le relâchement par containment des
phases l'atteint. Les trois équations de step sont prouvées par le
réducteur du **noyau** (`decide` sous `maxRecDepth 1000000`), sans
consommer `Oscillators.pulsar_period_three` (preuve `native_decide`,
interdite par la note c.212 du bestiaire). -/
/-- Phase 1 du pulsar (56 cellules, boîte `[-1, 13]²`) : la seule phase qui
déborde de la boîte 13×13 de la phase 0. Littéral trié lexicographiquement. -/
def pulsarP1 : Grid :=
  [(-1, 3), (-1, 9), (0, 3), (0, 9), (1, 3), (1, 4), (1, 8), (1, 9),
  (3, -1), (3, 0), (3, 1), (3, 4), (3, 5), (3, 7), (3, 8), (3, 11),
  (3, 12), (3, 13), (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (4, 11),
  (5, 3), (5, 4), (5, 8), (5, 9), (7, 3), (7, 4), (7, 8), (7, 9),
  (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (8, 11), (9, -1), (9, 0),
  (9, 1), (9, 4), (9, 5), (9, 7), (9, 8), (9, 11), (9, 12), (9, 13),
  (11, 3), (11, 4), (11, 8), (11, 9), (12, 3), (12, 9), (13, 3), (13, 9)]
/-- Phase 2 du pulsar (72 cellules, boîte `[0, 12]²`). Littéral trié. -/
def pulsarP2 : Grid :=
  [(0, 2), (0, 3), (0, 9), (0, 10), (1, 3), (1, 4), (1, 8), (1, 9),
  (2, 0), (2, 3), (2, 5), (2, 7), (2, 9), (2, 12), (3, 0), (3, 1),
  (3, 2), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12),
  (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (4, 11), (5, 2), (5, 3),
  (5, 4), (5, 8), (5, 9), (5, 10), (7, 2), (7, 3), (7, 4), (7, 8),
  (7, 9), (7, 10), (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (8, 11),
  (9, 0), (9, 1), (9, 2), (9, 4), (9, 5), (9, 7), (9, 8), (9, 10),
  (9, 11), (9, 12), (10, 0), (10, 3), (10, 5), (10, 7), (10, 9), (10, 12),
  (11, 3), (11, 4), (11, 8), (11, 9), (12, 2), (12, 3), (12, 9), (12, 10)]
set_option maxRecDepth 1000000 in
/-- La définition du pulsar est déjà canonique (triée, sans doublon) : le
noyau le certifie, puis `canonical_sortDedup` convertit. -/
theorem pulsar_canonical : Canonical pulsar := by
  have h : pulsar = sortDedup pulsar := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Idem pour la phase 1. -/
theorem pulsarP1_canonical : Canonical pulsarP1 := by
  have h : pulsarP1 = sortDedup pulsarP1 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Idem pour la phase 2. -/
theorem pulsarP2_canonical : Canonical pulsarP2 := by
  have h : pulsarP2 = sortDedup pulsarP2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Équation de step par le réducteur du noyau : la phase 0 évolue en
phase 1 (~4,5 min de réduction). -/
theorem pulsar_step1 : step pulsar = pulsarP1 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, phase 1 vers phase 2. -/
theorem pulsarP1_step : step pulsarP1 = pulsarP2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, phase 2 vers phase 0 : la boucle de période 3 est fermée. -/
theorem pulsarP2_step : step pulsarP2 = pulsar := by decide
/-- Décomposition triviale des itérés : deux pas sont la composition de
deux pas unitaires (`evolve` est l'itéré de `step`). -/
theorem evolve_two (g : Grid) : evolve 2 g = evolve 1 (evolve 1 g) := rfl
/-- De même pour trois pas. -/
theorem evolve_three (g : Grid) : evolve 3 g = evolve 1 (evolve 1 (evolve 1 g)) := rfl
/-- Chaîne des phases sous `evolve 1` : phase 0. -/
theorem pulsar_ev1 : evolve 1 pulsar = pulsarP1 := pulsar_step1
/-- Chaîne des phases : phase 1. -/
theorem pulsarP1_ev1 : evolve 1 pulsarP1 = pulsarP2 := pulsarP1_step
/-- Chaîne des phases : phase 2. -/
theorem pulsarP2_ev1 : evolve 1 pulsarP2 = pulsar := pulsarP2_step
/-- Période 3 du pulsar prouvée par le **noyau** : composition des trois
équations de step. La preuve `native_decide`
`Oscillators.pulsar_period_three` n'est pas consommée (note c.212). -/
theorem pulsar_period_three_kernel : evolve 3 pulsar = pulsar := by
  rw [evolve_three, pulsar_ev1, pulsarP1_ev1, pulsarP2_ev1]
set_option maxRecDepth 1000000 in
/-- Cadre de reconstruction de la phase 0 : offset `(-2, -2)` (marge 2
autour de la boîte `[0, 12]²`). -/
theorem pulsar_frame_off : (gridToMacroCellWithOffset pulsar).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 0 : côté 18 → niveau 5, cadre `[-2, 30)²`. -/
theorem pulsar_frame_lvl : (gridToMacroCellWithOffset pulsar).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la phase 1 : boîte `[-1, 13]²` → offset `(-3, -3)`, niveau 5
(cadre `[-3, 29)²`). -/
theorem pulsarP1_frame_off : (gridToMacroCellWithOffset pulsarP1).1 = (-3, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 1 : côté 20 → niveau 5. -/
theorem pulsarP1_frame_lvl : (gridToMacroCellWithOffset pulsarP1).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la phase 2 : boîte `[0, 12]²` → offset `(-2, -2)`. -/
theorem pulsarP2_frame_off : (gridToMacroCellWithOffset pulsarP2).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 2 : niveau 5. -/
theorem pulsarP2_frame_lvl : (gridToMacroCellWithOffset pulsarP2).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Containment des 9 combinaisons de phases `(r, i) < 3 × 3` : chaque
image `evolve i (evolve r pulsar)` vit dans le cadre de reconstruction
de la phase `r`. La phase 1 déborde de la boîte 13×13 mais son image
reste dans le cadre `[-2, 30)²` de la phase 0, qui l'englobe. -/
theorem pulsar_hwin : ∀ r, r < 3 → ∀ i, i < 3 → ∀ p ∈ evolve i (evolve r pulsar),
    (gridToMacroCellWithOffset (evolve r pulsar)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r pulsar)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r pulsar)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r pulsar)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r pulsar)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r pulsar)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, evolve_two, pulsar_ev1, pulsarP1_ev1, pulsarP2_ev1] <;>
    first
    | (rw [pulsar_frame_off, pulsar_frame_lvl]; decide)
    | (rw [pulsarP1_frame_off, pulsarP1_frame_lvl]; decide)
    | (rw [pulsarP2_frame_off, pulsarP2_frame_lvl]; decide)
/-- Capstone : le pulsar est admis par `hcap_of_period_mod` — première
instance concrète **non dyadique**. Pour tout horizon `t`, la
reconstruction de `evolve t pulsar` est capturée par Hashlife. -/
theorem pulsar_hcap_of_period_mod :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t pulsar)).2 = true :=
  hcap_of_period_mod pulsar pulsar_canonical (by decide)
    pulsar_period_three_kernel pulsar_hwin

/-! ### Témoins dyadiques `T = 2` : le clignotant et le crapaud (tranche 12, admission)

La docstring de `hashlife_correct_margin_of_period` annonce les témoins de sa
classe (« clignotant `T = 2`, crapaud `T = 2`, phare `T = 3` »). Le pulsar
(tranche 8b) en couvre la partie **non dyadique** ; les deux témoins
**dyadiques** manquaient. Puisque `2 ∣ 2^level` dès `level ≥ 1`, la chaîne
`hcap_of_period` les admet **directement** — sans le relâchement par
containment (`_mod`) que la période 3 exigeait.

Les deux phases du clignotant et la phase 0 du crapaud sont les définitions du
bestiaire `Conway.Life` (L206-212), réutilisées telles quelles : le seul
littéral neuf est la seconde phase du crapaud. Les périodes sont prouvées par
le réducteur du **noyau** (composition des équations de step), sans consommer
`blinker_period_two` ni `toad_period_two` : ces lemmes du bestiaire rendent
`isOscillator g 2 = true`, une forme `Bool` qui ne fournit pas l'égalité
`evolve T g = g` exigée par `hcap_of_period`. -/
/-- Seconde phase du crapaud (6 cellules, boîte `[0, 3] × [-1, 2]`), obtenue en
appliquant la règle à la phase 0 du bestiaire. Littéral trié. -/
def toadP2 : Grid :=
  [(0, 0), (0, 1), (1, 2), (2, -1), (3, 0), (3, 1)]
set_option maxRecDepth 1000000 in
/-- La seconde phase du crapaud est déjà canonique (triée, sans doublon) : le
noyau le certifie, puis `canonical_sortDedup` convertit. -/
theorem toadP2_canonical : Canonical toadP2 := by
  have h : toadP2 = sortDedup toadP2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- La phase 0 du crapaud, reprise du bestiaire, est canonique. -/
theorem toad_canonical : Canonical toad := by
  have h : toad = sortDedup toad := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Le clignotant horizontal du bestiaire est canonique. -/
theorem blinker_h_canonical : Canonical blinker_h := by
  have h : blinker_h = sortDedup blinker_h := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Idem pour la phase verticale. -/
theorem blinker_v_canonical : Canonical blinker_v := by
  have h : blinker_v = sortDedup blinker_v := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Équations de step du clignotant, par le réducteur du **noyau** : la forme
`Bool` du bestiaire (`blinker_step`) ne rend pas l'égalité. -/
theorem blinker_h_step : step blinker_h = blinker_v := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, phase verticale vers phase horizontale : la boucle de période 2. -/
theorem blinker_v_step : step blinker_v = blinker_h := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Équation de step du crapaud : phase 0 vers la seconde phase. -/
theorem toad_step : step toad = toadP2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, seconde phase vers phase 0 : la boucle de période 2 est fermée. -/
theorem toadP2_step : step toadP2 = toad := by decide
/-- Chaîne des phases sous `evolve 1` : clignotant horizontal. -/
theorem blinker_ev1 : evolve 1 blinker_h = blinker_v := blinker_h_step
/-- Chaîne des phases : clignotant vertical. -/
theorem blinkerV_ev1 : evolve 1 blinker_v = blinker_h := blinker_v_step
/-- Chaîne des phases : crapaud, phase 0. -/
theorem toad_ev1 : evolve 1 toad = toadP2 := toad_step
/-- Chaîne des phases : crapaud, seconde phase. -/
theorem toadP2_ev1 : evolve 1 toadP2 = toad := toadP2_step
set_option maxRecDepth 1000000 in
/-- Cadre de reconstruction du clignotant horizontal : boîte `[0, 2] × [0, 0]`,
offset `(-2, -2)`. -/
theorem blinker_frame_off : (gridToMacroCellWithOffset blinker_h).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre du clignotant horizontal : côté `max(2, 0) + 5 = 7` →
niveau 3, cadre `[-2, 6)²`. -/
theorem blinker_frame_lvl : (gridToMacroCellWithOffset blinker_h).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la phase verticale : boîte `[1, 1] × [-1, 1]`, offset `(-1, -3)`. -/
theorem blinkerV_frame_off : (gridToMacroCellWithOffset blinker_v).1 = (-1, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase verticale : niveau 3. -/
theorem blinkerV_frame_lvl : (gridToMacroCellWithOffset blinker_v).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre du crapaud, phase 0 : boîte `[0, 3] × [0, 1]`, offset `(-2, -2)`. -/
theorem toad_frame_off : (gridToMacroCellWithOffset toad).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre du crapaud, phase 0 : côté `max(3, 1) + 5 = 8` → niveau 3. -/
theorem toad_frame_lvl : (gridToMacroCellWithOffset toad).2.level = 3 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la seconde phase du crapaud : boîte `[0, 3] × [-1, 2]`, offset
`(-2, -3)`. -/
theorem toadP2_frame_off : (gridToMacroCellWithOffset toadP2).1 = (-2, -3) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la seconde phase : niveau 3. -/
theorem toadP2_frame_lvl : (gridToMacroCellWithOffset toadP2).2.level = 3 := by decide
/-- Période 2 du clignotant prouvée par le **noyau** : composition des deux
équations de step. -/
theorem blinker_period_two_kernel : evolve 2 blinker_h = blinker_h := by
  rw [evolve_two, blinker_ev1, blinkerV_ev1]
/-- Période 2 du crapaud prouvée par le **noyau**. -/
theorem toad_period_two_kernel : evolve 2 toad = toad := by
  rw [evolve_two, toad_ev1, toadP2_ev1]
/-- Divisibilité dyadique du clignotant : les deux phases sont de niveau 3, et
`2 ∣ 2^3`. C'est la prémisse finie qui distingue cette classe de celle du
pulsar (`3 ∤ 2^level`). -/
theorem blinker_hdiv : ∀ i, i < 2 →
    2 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i blinker_h)).2.level := by
  intro i hi
  interval_cases i
  · rw [evolve_zero, blinker_frame_lvl]
    decide
  · rw [blinker_ev1, blinkerV_frame_lvl]
    decide
/-- Divisibilité dyadique du crapaud : les deux phases sont de niveau 3. -/
theorem toad_hdiv : ∀ i, i < 2 →
    2 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i toad)).2.level := by
  intro i hi
  interval_cases i
  · rw [evolve_zero, toad_frame_lvl]
    decide
  · rw [toad_ev1, toadP2_frame_lvl]
    decide
/-- Containment des 4 combinaisons de phases `(r, i) < 2 × 2` du clignotant :
l'image `evolve i (evolve r blinker_h)` vit dans le cadre de reconstruction de
la phase `r`. Les deux phases tiennent dans un cadre de niveau 3 (côté 8), qui
absorbe le décalage d'une phase à l'autre. -/
theorem blinker_hwin : ∀ r, r < 2 → ∀ i, i < 2 → ∀ p ∈ evolve i (evolve r blinker_h),
    (gridToMacroCellWithOffset (evolve r blinker_h)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r blinker_h)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r blinker_h)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r blinker_h)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r blinker_h)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r blinker_h)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, blinker_ev1, blinkerV_ev1] <;>
    first
    | (rw [blinker_frame_off, blinker_frame_lvl]; decide)
    | (rw [blinkerV_frame_off, blinkerV_frame_lvl]; decide)
/-- Containment des 4 combinaisons de phases `(r, i) < 2 × 2` du crapaud. -/
theorem toad_hwin : ∀ r, r < 2 → ∀ i, i < 2 → ∀ p ∈ evolve i (evolve r toad),
    (gridToMacroCellWithOffset (evolve r toad)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r toad)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r toad)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r toad)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r toad)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r toad)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, toad_ev1, toadP2_ev1] <;>
    first
    | (rw [toad_frame_off, toad_frame_lvl]; decide)
    | (rw [toadP2_frame_off, toadP2_frame_lvl]; decide)
/-- Capstone : le clignotant est admis par `hcap_of_period` — premier témoin
**dyadique** de la classe périodique. Pour tout horizon `t`, la reconstruction
de `evolve t blinker_h` est capturée par Hashlife. -/
theorem blinker_hcap_of_period :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t blinker_h)).2 = true :=
  hcap_of_period blinker_h blinker_h_canonical (by decide)
    blinker_period_two_kernel blinker_hdiv
/-- Capstone : le crapaud est admis par `hcap_of_period`. -/
theorem toad_hcap_of_period :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t toad)).2 = true :=
  hcap_of_period toad toad_canonical (by decide)
    toad_period_two_kernel toad_hdiv


/-! ## Invariance par translation de la reconstruction (tranche 3, étape 7, brique 1)

Le scoping étape 7 identifie la brique manquante pour la classe des **vaisseaux**
(`evolve p g = shift v g`, dérive + période) : la reconstruction
`gridToMacroCellWithOffset` est **invariante par translation** — translater la
grille décale l'offset du cadre mais laisse la MacroCell (le quadtree) inchangée.
C'est ce qui réduira la trajectoire d'un vaisseau à ses `p` phases : chaque
`evolve t g` est un `shift` d'une phase, et le `shift` disparaît au passage dans
la reconstruction. La chaîne : bornes min/max de la boîte translatées
(`gridRowMin_shift` etc., via les témoins d'atteinte et `mem_shift`), puis le
cadre suit (`gridFrame_shift` : offset translaté, niveau inchangé car les
portées sont invariantes), puis le quadtree suit (`buildFromGrid_shift`, par
induction sur le niveau via `elem`/`mem_shift`), d'où la MacroCell reconstruite
est la même (`gridToMacroCellWithOffset_shift`). -/

/-- L'image d'une cellule vivante est vivante dans la grille translatée :
    forme directe (direction ← de `mem_shift`), temoin explicite. -/
theorem mem_shift_image (v : Int × Int) (g : Grid) (p : Int × Int) (hp : p ∈ g) :
    (p.1 + v.1, p.2 + v.2) ∈ shift v g := by
  rw [mem_shift]
  have heq : (p.1 + v.1 - v.1, p.2 + v.2 - v.2) = p := by ext <;> omega
  rw [heq]; exact hp

/-- La translation préserve la non-vacuité : l'image d'une cellule vivante
    témoigne que `shift v g` n'est pas vide. -/
theorem shift_ne_nil (v : Int × Int) (g : Grid) (hg : g ≠ []) : shift v g ≠ [] := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ g := by
    cases g with
    | nil => exact absurd rfl hg
    | cons p ps => exact ⟨p, by simp⟩
  intro hnil
  have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
  rw [hnil] at himg
  exact absurd himg (by simp)

/-- **Aide générique : un `foldl` de `max` (via `proj`) est *atteint*** — le
    résultat est soit le départ `acc`, soit la projection d'un élément de la
    liste. Jumeau de `foldl_proj_min_attained` (MacroCell L572) pour le max,
    avec les branches de `le_total` échangées. -/
theorem foldl_proj_max_attained (ps : Grid) (proj : Int × Int → Int) (acc : Int) :
    ps.foldl (fun m q => max m (proj q)) acc = acc ∨
    ∃ p ∈ ps, ps.foldl (fun m q => max m (proj q)) acc = proj p := by
  induction ps generalizing acc with
  | nil => left; rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rcases ih (max acc (proj q)) with h | ⟨p, hp, hval⟩
    · rcases le_total acc (proj q) with hle | hle
      · right; exact ⟨q, by simp, by rw [h]; omega⟩
      · left; rw [h]; omega
    · right; exact ⟨p, by simp [hp], hval⟩

/-- Le maximum de ligne d'une grille non vide est *atteint* par une cellule
    vivante. Jumeau colonne-ligne de `gridRowMin_mem` (MacroCell L590). -/
theorem gridRowMax_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.1 = gridRowMax g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridRowMax]
    rcases foldl_proj_max_attained ps (·.1) p₀.1 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- Le minimum de colonne d'une grille non vide est *atteint* par une cellule
    vivante. Jumeau de `gridRowMin_mem` sur les colonnes. -/
theorem gridColMin_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.2 = gridColMin g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMin]
    rcases foldl_proj_min_attained ps (·.2) p₀.2 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- Le maximum de colonne d'une grille non vide est *atteint* par une cellule
    vivante. Jumeau de `gridRowMin_mem` sur les colonnes. -/
theorem gridColMax_mem (g : Grid) (hg : g ≠ []) :
    ∃ p ∈ g, p.2 = gridColMax g := by
  cases g with
  | nil => exact absurd rfl hg
  | cons p₀ ps =>
    simp only [gridColMax]
    rcases foldl_proj_max_attained ps (·.2) p₀.2 with h | ⟨p, hp, hval⟩
    · exact ⟨p₀, by simp, h.symm⟩
    · exact ⟨p, by simp [hp], hval.symm⟩

/-- La boîte englobante suit la translation : minimum de ligne translaté
    de `v.1`. Chaque direction se ferme par le temoin d'atteinte d'un côté
    (`gridRowMin_mem`), la borne globale de l'autre
    (`gridRowMin_lower_bound`, étape 5). -/
theorem gridRowMin_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridRowMin (shift v g) = gridRowMin g + v.1 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · obtain ⟨p, hp, hval⟩ := gridRowMin_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := gridRowMin_le_of_mem _ _ himg
    omega
  · apply gridRowMin_lower_bound _ _ hsne
    intro r hr
    have hpre : (r.1 - v.1, r.2 - v.2) ∈ g := (mem_shift v g r).mp hr
    have := gridRowMin_le_of_mem g _ hpre
    omega

/-- La boîte englobante suit la translation : maximum de ligne translaté
    de `v.1`. Miroir de `gridRowMin_shift` avec `gridRowMax_mem` (atteinte)
    et `gridRowMax_upper_bound` (borne, étape 5). -/
theorem gridRowMax_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridRowMax (shift v g) = gridRowMax g + v.1 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · have hb := gridRowMax_upper_bound (shift v g) (gridRowMax g + v.1 + 1) hsne
      (fun p hp => by
        have hpre : (p.1 - v.1, p.2 - v.2) ∈ g := (mem_shift v g p).mp hp
        have := le_gridRowMax_of_mem g _ hpre
        omega)
    omega
  · obtain ⟨p, hp, hval⟩ := gridRowMax_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := le_gridRowMax_of_mem _ _ himg
    omega

/-- La boîte englobante suit la translation : minimum de colonne translaté
    de `v.2`. Miroir colonne de `gridRowMin_shift`. -/
theorem gridColMin_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridColMin (shift v g) = gridColMin g + v.2 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · obtain ⟨p, hp, hval⟩ := gridColMin_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := gridColMin_le_of_mem _ _ himg
    omega
  · apply gridColMin_lower_bound _ _ hsne
    intro r hr
    have hpre : (r.1 - v.1, r.2 - v.2) ∈ g := (mem_shift v g r).mp hr
    have := gridColMin_le_of_mem g _ hpre
    omega

/-- La boîte englobante suit la translation : maximum de colonne translaté
    de `v.2`. Miroir colonne de `gridRowMax_shift`. -/
theorem gridColMax_shift (v : Int × Int) (g : Grid) (hg : g ≠ []) :
    gridColMax (shift v g) = gridColMax g + v.2 := by
  have hsne : shift v g ≠ [] := shift_ne_nil v g hg
  apply le_antisymm
  · have hb := gridColMax_upper_bound (shift v g) (gridColMax g + v.2 + 1) hsne
      (fun p hp => by
        have hpre : (p.1 - v.1, p.2 - v.2) ∈ g := (mem_shift v g p).mp hp
        have := le_gridColMax_of_mem g _ hpre
        omega)
    omega
  · obtain ⟨p, hp, hval⟩ := gridColMax_mem g hg
    have himg : (p.1 + v.1, p.2 + v.2) ∈ shift v g := mem_shift_image v g p hp
    have := le_gridColMax_of_mem _ _ himg
    omega

/-- Le test de feuille de `buildFromGrid` est invariant par translation :
    `elem` au point translaté de la grille translatée egal `elem` au point
    original de la grille originale. Les deux sens de `mem_shift` ferment
    les cas mixtes. -/
theorem elem_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) :
    (shift v g).elem (r0 + v.1, c0 + v.2) = g.elem (r0, c0) := by
  by_cases h : (r0, c0) ∈ g
  · rw [List.elem_iff.mpr h]
    exact List.elem_iff.mpr (mem_shift_image v g _ h)
  · have hf : g.elem (r0, c0) = false := by
      cases hbool : g.elem (r0, c0) with
      | true => exact absurd (List.elem_iff.mp hbool) h
      | false => rfl
    have hf' : (shift v g).elem (r0 + v.1, c0 + v.2) = false := by
      cases hbool : (shift v g).elem (r0 + v.1, c0 + v.2) with
      | true =>
        exact absurd (List.elem_iff.mp hbool) (fun hm => h (by
          have hpre := (mem_shift v g _).mp hm
          have heq : (r0 + v.1 - v.1, c0 + v.2 - v.2) = (r0, c0) := by ext <;> omega
          rw [heq] at hpre
          exact hpre))
      | false => rfl
    rw [hf', hf]

/-- **Le quadtree suit la translation** : reconstruire la grille translatée
    depuis l'origine translatée redonne le quadtree original. Induction sur le
    niveau — feuille par `elem_shift`, noeud par IH sur les quatre quadrants
    (les offsets de quadrant `(r0 + v.1) + 2^n` se réassocient vers
    `(r0 + 2^n) + v.1` par `ring` sur les casts). -/
theorem buildFromGrid_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) (lvl : Nat) :
    MacroCell.buildFromGrid (shift v g) (r0 + v.1) (c0 + v.2) lvl
      = MacroCell.buildFromGrid g r0 c0 lvl := by
  induction lvl generalizing r0 c0 with
  | zero =>
    simp only [MacroCell.buildFromGrid]
    rw [elem_shift]
  | succ n ih =>
    simp only [MacroCell.buildFromGrid]
    rw [show (c0 : Int) + v.2 + (2 ^ n : Nat) = c0 + (2 ^ n : Nat) + v.2 from by
        push_cast; ring,
        show (r0 : Int) + v.1 + (2 ^ n : Nat) = r0 + (2 ^ n : Nat) + v.1 from by
        push_cast; ring,
        ih r0 c0, ih r0 (c0 + (2 ^ n : Nat)),
        ih (r0 + (2 ^ n : Nat)) c0, ih (r0 + (2 ^ n : Nat)) (c0 + (2 ^ n : Nat))]

/-- **Le cadre suit la translation** : `gridFrame` de la grille translatée
    egale le cadre original avec l'offset translaté et le **même niveau** —
    les portées `(rMax + v) - (rMin + v)` sont invariantes, donc hauteur,
    largeur et `ceilLog2` coïncident. -/
theorem gridFrame_shift (v : Int × Int) (g : Grid) (r0 c0 : Int) (lvl : Nat)
    (hframe : gridFrame g = ((r0, c0), lvl)) (hne : g ≠ []) :
    gridFrame (shift v g) = ((r0 + v.1, c0 + v.2), lvl) := by
  cases g with
  | nil => exact absurd rfl hne
  | cons p₀ ps =>
    have hne' : p₀ :: ps ≠ [] := List.cons_ne_nil p₀ ps
    have hsne : shift v (p₀ :: ps) ≠ [] := shift_ne_nil v _ hne'
    obtain ⟨q₀, qs, hq⟩ : ∃ q₀ qs, shift v (p₀ :: ps) = q₀ :: qs := by
      cases h : shift v (p₀ :: ps) with
      | nil => exact absurd h hsne
      | cons q₀ qs => exact ⟨q₀, qs, rfl⟩
    have h1 : gridRowMin (q₀ :: qs) = gridRowMin (p₀ :: ps) + v.1 := by
      rw [← hq]; exact gridRowMin_shift v _ hne'
    have h2 : gridRowMax (q₀ :: qs) = gridRowMax (p₀ :: ps) + v.1 := by
      rw [← hq]; exact gridRowMax_shift v _ hne'
    have h3 : gridColMin (q₀ :: qs) = gridColMin (p₀ :: ps) + v.2 := by
      rw [← hq]; exact gridColMin_shift v _ hne'
    have h4 : gridColMax (q₀ :: qs) = gridColMax (p₀ :: ps) + v.2 := by
      rw [← hq]; exact gridColMax_shift v _ hne'
    have hfr : gridFrame (p₀ :: ps)
        = ((gridRowMin (p₀ :: ps) - 2, gridColMin (p₀ :: ps) - 2),
           MacroCell.ceilLog2 (max (gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat
                                    (gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat)) := rfl
    rw [hfr] at hframe
    rw [Prod.mk.injEq] at hframe
    obtain ⟨hp, hlvl⟩ := hframe
    rw [Prod.mk.injEq] at hp
    obtain ⟨hr0, hc0⟩ := hp
    rw [hq]
    have hfr' : gridFrame (q₀ :: qs)
        = ((gridRowMin (q₀ :: qs) - 2, gridColMin (q₀ :: qs) - 2),
           MacroCell.ceilLog2 (max (gridRowMax (q₀ :: qs) - gridRowMin (q₀ :: qs) + 5).toNat
                                    (gridColMax (q₀ :: qs) - gridColMin (q₀ :: qs) + 5).toNat)) := rfl
    rw [hfr']
    have hrnn : gridRowMin (p₀ :: ps) ≤ gridRowMax (p₀ :: ps) :=
      gridRowMin_le_gridRowMax _ hne'
    have hcnn : gridColMin (p₀ :: ps) ≤ gridColMax (p₀ :: ps) :=
      gridColMin_le_gridColMax _ hne'
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · dsimp only; omega
    · dsimp only; omega
    · have hH : (gridRowMax (q₀ :: qs) - gridRowMin (q₀ :: qs) + 5).toNat
          = (gridRowMax (p₀ :: ps) - gridRowMin (p₀ :: ps) + 5).toNat := by omega
      have hW : (gridColMax (q₀ :: qs) - gridColMin (q₀ :: qs) + 5).toNat
          = (gridColMax (p₀ :: ps) - gridColMin (p₀ :: ps) + 5).toNat := by omega
      rw [hH, hW, hlvl]

/-- **La reconstruction est invariante par translation** (conclusion de la
    brique 1) : la MacroCell reconstruite d'une grille translatée est
    exactement celle de la grille originale — seul l'offset du cadre bouge.
    Cas vide : les deux reconstructions sont la feuille morte de niveau 0.
    Cas non vide : `gridFrame_shift` + `buildFromGrid_shift`. -/
theorem gridToMacroCellWithOffset_shift (v : Int × Int) (g : Grid) :
    (gridToMacroCellWithOffset (shift v g)).2 = (gridToMacroCellWithOffset g).2 := by
  by_cases hg : g = []
  · subst hg
    have hnil : shift v [] = [] := rfl
    rw [hnil]
  · obtain ⟨r0, c0, lvl, hframe⟩ : ∃ r0 c0 lvl, gridFrame g = ((r0, c0), lvl) :=
      ⟨(gridFrame g).1.1, (gridFrame g).1.2, (gridFrame g).2, rfl⟩
    have hframe' := gridFrame_shift v g r0 c0 lvl hframe hg
    simp only [gridToMacroCellWithOffset, hframe, hframe']
    exact buildFromGrid_shift v g r0 c0 lvl

/-! ## L3 classe des vaisseaux — hcap des spaceships (tranche 3, étape 7)

Troisième maillon L3 **entièrement clos** : la classe des vaisseaux
(`evolve p g = shift v g` — l'API `IsSpaceship p v g` de HashlifeCorrectness
déplie exactement `0 < p ∧ Canonical g ∧ evolve p g = shift v g`, donc ces
énoncés s'appliquent mot pour mot aux vaisseaux du bestiaire : glider
`p = 4, v = (1, -1)`, LWSS `p = 4, v = (0, 2)`).

La composition que l'adjoint po-2025 réservait explicitement à po-2024 : la
dérive remplace le point fixe des oscillateurs, donc la capture combine
(i) la **réduction au résidu modulo `p` avec dérive** — `evolve t g` est un
`shift ((t/p)•v)` de la phase `evolve (t%p) g` ; (ii) **l'invariance par
translation de la reconstruction** (brique 1) — le `shift` disparaît dans
`gridToMacroCellWithOffset`, ramenant la capture aux seules `p` phases ;
(iii) la **fenêtre du saut absorbe la dérive** — le contenu paddé vit dans
`[3·2^(k-1), 5·2^(k-1))` et `q = 2^k/p` périodes le dérivent de `q•v`, donc
le test `[2^k, 2^k + 2^(k+1))²` contient la génération finale ssi
`|q·v.i| ≤ 2^(k-1)`, i.e. **`2·|v.i| ≤ p` — vitesse au plus c/2**. LWSS
(`v = (0, 2)`, `p = 4`) atteint la borne exactement ; le glider
(`v = (1, -1)`, `p = 4`) la vérifie strictement. -/

/-- **Chaque phase d'un vaisseau est un vaisseau.** Si `evolve p g = shift v g`,
    alors toute phase `evolve r g` vérifie la même relation : l'évolution
    commute à elle-même et au shift. Miroir exact de `evolve_phase_fix` avec
    le point fixe remplacé par la relation de dérive. -/
theorem evolve_spaceship_phase {p : Nat} (g : Grid) (v : Int × Int)
    (hship : evolve p g = shift v g) (r : Nat) :
    evolve p (evolve r g) = shift v (evolve r g) := by
  rw [← evolve_add, Nat.add_comm p r, evolve_add, hship, evolve_shift]

/-- **`m` périodes de vaisseau dérivent de `m•v`.** Copie locale adaptée de
    `evolve_mulF_of_period` : `evolve (m * p) g = shift (m•v) g`, par
    induction sur `m` via `evolve_add`, `evolve_shift` et `shift_shift`.
    Le cas de base exige `shift_zero` (grille canonique). -/
theorem evolve_spaceship_mulF {p : Nat} (g : Grid) (hg : Canonical g) (v : Int × Int)
    (hship : evolve p g = shift v g) (m : Nat) :
    evolve (m * p) g = shift (((m : Int) * v.1), ((m : Int) * v.2)) g := by
  induction m with
  | zero =>
    rw [Nat.zero_mul, evolve_zero, Nat.cast_zero, Int.zero_mul, Int.zero_mul]
    exact (shift_zero hg).symm
  | succ m ih =>
    have hsplit : (m + 1) * p = m * p + p := by ring
    rw [hsplit, evolve_add, hship, ← evolve_shift, ih, shift_shift]
    have h1 : v.1 + ((m : Int) * v.1) = ((m + 1 : Nat) : Int) * v.1 := by
      rw [Nat.cast_succ]; ring
    have h2 : v.2 + ((m : Int) * v.2) = ((m + 1 : Nat) : Int) * v.2 := by
      rw [Nat.cast_succ]; ring
    rw [h1, h2]

/-- **Réduction de la trajectoire au résidu modulo `p`, avec dérive.** Pour un
    vaisseau, `evolve t g = shift ((t/p)•v) (evolve (t % p) g)` — le quotient
    `t / p` de périodes complètes devient une translation composante par
    composante, le résidu `t % p` porte la phase. Miroir de `evolve_mod_period`
    où le quotient ne disparaissait pas mais devenait un shift. -/
theorem evolve_spaceship_mod {p : Nat} (g : Grid) (hg : Canonical g) (v : Int × Int)
    (hship : evolve p g = shift v g) (t : Nat) :
    evolve t g = shift (((t / p : Nat) : Int) * v.1, ((t / p : Nat) : Int) * v.2)
      (evolve (t % p) g) := by
  have hsplit : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
  have hg' : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0, evolve_zero]; exact hg
    · exact canonical_evolve_of_pos hpos _
  conv_lhs => rw [hsplit, evolve_add, Nat.mul_comm]
  exact evolve_spaceship_mulF _ hg' v (evolve_spaceship_phase g v hship _) _

/-- **Interface (c) tranche 3, étape 7 — la classe des vaisseaux de vitesse
    ≤ c/2 est capturée.** Version `jumpCapturedF` du critère vaisseau : tout
    motif `evolve p (c.toGrid (0,0)) = shift v (c.toGrid (0,0))` porté par une
    cellule bien formée de niveau `k ≥ 1`, avec `p ∣ 2^k` et la borne de
    vitesse `2·|v.i| ≤ p` (les deux signes, chaque coordonnée), satisfait le
    prédicat de capture. La génération finale du jump est le contenu paddé
    dérivé de `q•v` (`q = 2^k/p`) : le contenu vit dans `[3·2^(k-1), 5·2^(k-1))²`
    (géométrie `padCenter2` + `cellWfF_toGrid_bounds`), la dérive le déplace
    d'au plus `2^(k-1)` par coordonnée, donc il reste dans la fenêtre du test
    `[2^k, 2^k + 2^(k+1))²`. La monotonicité du produit `q·(2·v.i) ≤ q·p = 2^k`
    transforme la borne de vitesse en borne de dérive — le seul pas non
    linéaire, établi explicitement. -/
theorem jumpCapturedF_of_spaceship (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {p : Nat} (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hdiv : p ∣ 2 ^ c.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF c = true := by
  obtain ⟨hspd1a, hspd1b⟩ := hspd1
  obtain ⟨hspd2a, hspd2b⟩ := hspd2
  obtain ⟨q, hq⟩ := hdiv
  have hcw : cellWf c := cellWf_of_wf c hwf
  have hcan : Canonical (c.toGrid (0, 0)) := canonical_sortDedup _
  have hmul : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = shift ((q : Int) * v.1, (q : Int) * v.2) (c.toGrid (0, 0)) := by
    rw [hq, Nat.mul_comm]
    exact evolve_spaceship_mulF _ hcan v hship q
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int) + (q : Int) * v.1,
               (3 * 2 ^ (c.level - 1) : Int) + (q : Int) * v.2)
          (c.toGrid (0, 0)) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmul, shift_shift]
  rw [jumpCapturedF_iff]
  intro p' hp'
  rw [hfinal, mem_shift] at hp'
  obtain ⟨hb1, hb2, hb3, hb4⟩ := cellWfF_toGrid_bounds hcw 0 0 hp'
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  have hqnn : (0 : Int) ≤ (q : Nat) := by positivity
  have hcast : ((q : Nat) : Int) * ((p : Nat) : Int) = ((2 ^ c.level : Nat) : Int) := by
    rw [← Nat.cast_mul, Nat.mul_comm q p, hq]
  have hbridge : ((2 ^ c.level : Nat) : Int) = (2 ^ c.level : Int) :=
    (Nat.cast_pow 2 c.level).symm
  have hqA : 2 * ((q : Int) * v.1) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (2 * v.1) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left hspd1b hqnn
    have e1 : (q : Int) * (2 * v.1) = 2 * ((q : Int) * v.1) := by ring
    omega
  have hqB : 2 * (-((q : Int) * v.1)) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (-(2 * v.1)) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : (q : Int) * (-(2 * v.1)) = 2 * (-((q : Int) * v.1)) := by ring
    omega
  have hqC : 2 * ((q : Int) * v.2) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (2 * v.2) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left hspd2b hqnn
    have e1 : (q : Int) * (2 * v.2) = 2 * ((q : Int) * v.2) := by ring
    omega
  have hqD : 2 * (-((q : Int) * v.2)) ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : (q : Int) * (-(2 * v.2)) ≤ (q : Int) * ((p : Nat) : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : (q : Int) * (-(2 * v.2)) = 2 * (-((q : Int) * v.2)) := by ring
    omega
  omega

/-- **Commutativité des translations.** Translater par `v` puis par `w`
    egale translater par `w` puis par `v` : les deux compositions aboutissent
    au vecteur somme. Par `shift_shift` sur chaque côté (paires explicitées),
    puis égalité des vecteurs composante par composante. -/
theorem shift_comm (v w : Int × Int) (g : Grid) :
    shift v (shift w g) = shift w (shift v g) := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  have h1 : shift (v1, v2) (shift (w1, w2) g) = shift (v1 + w1, v2 + w2) g :=
    shift_shift _ _ _ _ _
  have h2 : shift (w1, w2) (shift (v1, v2) g) = shift (w1 + v1, w2 + v2) g :=
    shift_shift _ _ _ _ _
  rw [h1, h2]
  congr 1
  ext <;> ring

/-- **Transport de la relation de vaisseau à la reconstruction (rendue à
    l'origine).** L'analogue de `periodic_fix_toGrid_zero` pour la dérive :
    si `g` est canonique et vérifie `evolve p g = shift v g`, la MacroCell
    reconstruite rendue à l'origine vérifie la même relation — navette
    `toGrid_shift_grid`, commutation `evolve_shift`, round-trip ÉGALITÉ. -/
theorem spaceship_step_toGrid_zero (g : Grid) (hg : Canonical g) {p : Nat}
    (v : Int × Int) (hship : evolve p g = shift v g) :
    evolve p ((gridToMacroCellWithOffset g).2.toGrid (0, 0))
      = shift v ((gridToMacroCellWithOffset g).2.toGrid (0, 0)) := by
  have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
      = g := toGrid_gridToMacroCellWithOffset_eq g hg
  have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
      = shift (0 - (gridToMacroCellWithOffset g).1.1,
               0 - (gridToMacroCellWithOffset g).1.2)
          ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
    toGrid_shift_grid _ 0 0 _ _
  rw [hshift, ← evolve_shift, hrt, hship, shift_comm]

/-- **Capture de la reconstruction d'un vaisseau.** Pour toute phase canonique
    `g` d'un vaisseau (`evolve p g = shift v g`), dont le niveau de
    reconstruction divise l'horizon du saut (`p ∣ 2^level`) et dont la vitesse
    vérifie `2·|v.i| ≤ p`, la reconstruction satisfait le prédicat de saut —
    `jumpCapturedF_of_spaceship` consommé au niveau de la reconstruction, avec
    wf (`buildFromGrid_wf`), niveau (`1 ≤ lvl` dès `g ≠ []`, borne n-aware) et
    relation de dérive transportée (`spaceship_step_toGrid_zero`). Cas vide :
    la reconstruction est une feuille morte de niveau 0, décidée par le noyau. -/
theorem jumpCapturedF_reconstruction_of_spaceship (g : Grid) (hg : Canonical g)
    {p : Nat} (v : Int × Int) (hship : evolve p g = shift v g)
    (hdiv : p ∣ 2 ^ (gridToMacroCellWithOffset g).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    exact jumpCapturedF_of_spaceship _ hwf hlvl v
      (spaceship_step_toGrid_zero g hg v hship) hdiv hspd1 hspd2

/-- **hcap de la classe des vaisseaux, trajectoire complète.** Pour un vaisseau
    canonique de période `p > 0`, dont **chaque phase** a un niveau de
    reconstruction divisible par `p` et dont la vitesse vérifie `2·|v.i| ≤ p`,
    tout instant `t` est capturé : la trajectoire se réduit à la phase `t % p`
    **dérivée** de `(t/p)•v` (`evolve_spaceship_mod`), la translation
    disparaît dans la reconstruction (`gridToMacroCellWithOffset_shift`,
    brique 1), et la phase — canonique, vaisseau elle-même
    (`evolve_spaceship_phase`) — est capturée. La prémisses de divisibilité et
    de vitesse sont finies : elles portent sur les `p` phases seulement. -/
theorem hcap_of_spaceship (g : Grid) (hg : Canonical g) {p : Nat} (hp0 : 0 < p)
    (v : Int × Int) (hship : evolve p g = shift v g)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i g)).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_spaceship_mod g hg v hship t, gridToMacroCellWithOffset_shift]
  have hr : t % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_spaceship _ hcan v
    (evolve_spaceship_phase g v hship _) (hdiv _ hr) hspd1 hspd2

/-- **L3 clos pour la classe des vaisseaux de vitesse ≤ c/2 : correction
    Hashlife des spaceships.** Corollaire d'assemblage — le troisième cas de
    la décomposition P4.4 où le maillon L3 est **entièrement prouvé**, et la
    composition que le scoping réservait à cette lane : pour toute MacroCell
    dont la grille rendue à l'origine est un vaisseau `p > 0` de vitesse
    `2·|v.i| ≤ p` (chaque phase de niveau divisible par `p`), l'égalité globale
    `hashlife_correctN` s'applique à tout horizon `2^k` sous `centralCorrect`.
    La classe couvre glider (`p = 4`, `v = (1, -1)`) et LWSS (`p = 4`,
    `v = (0, 2)`, la borne exacte) dès que le niveau atteint `log₂ p = 2`. -/
theorem hashlife_correct_margin_of_spaceship (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_spaceship _ (canonical_sortDedup _) hp0 v hship hdiv hspd1 hspd2 t)

/-! ## Tranche 9 — vaisseaux de période arbitraire (miroir 8a/8b)

Relaxation miroir des tranches 8a/8b, appliquée à la classe des vaisseaux :
dans `jumpCapturedF_of_spaceship`, la divisibilité `p ∣ 2^level` ne servait qu'à
fabriquer la retombée exacte `evolve (2^level) g = shift (q•v) g` — tout vaisseau
de période non dyadique en était exclu (le plus petit vaisseau c/3 connu vit à
période 3 ; sir Robin, p = 6, n'est pas une puissance de 2). Ici le saut se
replie par `evolve_spaceship_mod` — la phase `2^level % p` dérivée du quotient
`(2^level/p)•v` — contre deux contreparties : **spatiale** (`hwin` : chaque
phase de l'orbite tient dans la boîte `[0, 2^level)²` au cadrage origine) et
**cinétique** (bornes de vitesse inchangées `2·|v.i| ≤ p` : la dérive du
quotient reste bornée par `2^(level-1)` car `p·(2^level/p) ≤ 2^level`). Le cas
dyadique reste une instance. -/

/-- **Tranche 9 — capture des vaisseaux de période arbitraire.** Généralisation
    de `jumpCapturedF_of_spaceship` : la divisibilité `p ∣ 2^c.level` n'y
    servait qu'à fabriquer la retombée exacte (« le saut de horizon `2^level`
    retombe sur le motif dérivé de q•v »), ce qui exclut de facto toute période
    non dyadique. Ici le repli est modulo (`evolve_spaceship_mod` : le saut
    atterrit sur la phase `2^level % p` dérivée de `(2^level/p)•v`), la
    contrepartie spatiale `hwin` demande chaque phase de l'orbite dans la boîte
    de la phase de départ (bornes `[0, 2^level)²` au cadrage origine —
    exactement ce que `cellWfF_toGrid_bounds` donne pour la phase elle-même),
    et les bornes de vitesse `2·|v.i| ≤ p` bornent la dérive : la monotonicité
    `Q·(2·|v.i|) ≤ Q·p ≤ 2^level` (avec `Q = 2^level/p`) donne
    `|Q·v.i| ≤ 2^(level-1)`, la phase vit dans la boîte décalée de
    `3·2^(level-1)`, donc la génération finale reste dans la fenêtre du test
    `[2^level, 2^level + 2^(level+1))²`. -/
theorem jumpCapturedF_of_spaceship_mod (c : MacroCell) (hwf : c.wf = true)
    (hlvl : 1 ≤ c.level) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hwin : ∀ i, i < p → ∀ w ∈ evolve i (c.toGrid (0, 0)),
      (0 : Int) ≤ w.1 ∧ w.1 < (2 ^ c.level : Int) ∧
        (0 : Int) ≤ w.2 ∧ w.2 < (2 ^ c.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF c = true := by
  obtain ⟨hspd1a, hspd1b⟩ := hspd1
  obtain ⟨hspd2a, hspd2b⟩ := hspd2
  have hr' : 2 ^ c.level % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (c.toGrid (0, 0)) := canonical_sortDedup _
  have hmod : evolve (2 ^ c.level) (c.toGrid (0, 0))
      = shift ((((2 ^ c.level / p : Nat) : Int) * v.1),
               (((2 ^ c.level / p : Nat) : Int) * v.2))
          (evolve (2 ^ c.level % p) (c.toGrid (0, 0))) :=
    evolve_spaceship_mod _ hcan v hship _
  have hfinal : evolve (2 ^ c.level) ((padCenter2 c).toGrid (0, 0))
      = shift ((3 * 2 ^ (c.level - 1) : Int)
                 + (((2 ^ c.level / p : Nat) : Int) * v.1),
               (3 * 2 ^ (c.level - 1) : Int)
                 + (((2 ^ c.level / p : Nat) : Int) * v.2))
          (evolve (2 ^ c.level % p) (c.toGrid (0, 0))) := by
    rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, hmod, shift_shift]
  rw [jumpCapturedF_iff]
  intro w hw
  rw [hfinal, mem_shift] at hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin _ hr' _ hw
  dsimp only at hb1 hb2 hb3 hb4
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  have hy : (0 : Int) ≤ 2 ^ (c.level - 1) := by positivity
  have hqnn : (0 : Int) ≤ ((2 ^ c.level / p : Nat) : Int) := by positivity
  have hqple : ((2 ^ c.level / p : Nat) : Int) * (p : Int)
      ≤ (2 ^ c.level : Int) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have hqA : 2 * (((2 ^ c.level / p : Nat) : Int) * v.1)
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.1)
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left hspd1b hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.1)
        = 2 * (((2 ^ c.level / p : Nat) : Int) * v.1) := by ring
    omega
  have hqB : 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.1))
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.1))
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.1))
        = 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.1)) := by ring
    omega
  have hqC : 2 * (((2 ^ c.level / p : Nat) : Int) * v.2)
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.2)
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left hspd2b hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (2 * v.2)
        = 2 * (((2 ^ c.level / p : Nat) : Int) * v.2) := by ring
    omega
  have hqD : 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.2))
      ≤ 2 * (2 ^ (c.level - 1) : Int) := by
    have e0 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.2))
        ≤ ((2 ^ c.level / p : Nat) : Int) * (p : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hqnn
    have e1 : ((2 ^ c.level / p : Nat) : Int) * (-(2 * v.2))
        = 2 * (-(((2 ^ c.level / p : Nat) : Int) * v.2)) := by ring
    omega
  omega

/-- **Tranche 9 — capture de la reconstruction d'un vaisseau, périodes
    arbitraires.** Variante de `jumpCapturedF_reconstruction_of_spaceship` :
    la prémisse de divisibilité est remplacée par le containment des phases
    dans le cadre de reconstruction de `g` (coordonnées absolues). Le
    transport au cadrage origine de la cellule passe par `toGrid_shift_grid` +
    `evolve_shift`. -/
theorem jumpCapturedF_reconstruction_of_spaceship_mod (g : Grid) (hg : Canonical g)
    {p : Nat} (hp0 : 0 < p) (v : Int × Int) (hship : evolve p g = shift v g)
    (hwin : ∀ i, i < p → ∀ w ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset g).1.1
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
      unfold gridToMacroCellWithOffset
      exact buildFromGrid_wf g _ _ _
    have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i, i < p → ∀ w ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (0 : Int) ≤ w.1 ∧ w.1 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
        (0 : Int) ≤ w.2 ∧ w.2 < (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
      intro i hi w hw
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hw
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hwin i hi _ hw
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_spaceship_mod _ hwf hlvl hp0 v
      (spaceship_step_toGrid_zero g hg v hship) hwin' hspd1 hspd2

/-- **Tranche 9 — hcap de la classe des vaisseaux, périodes arbitraires.**
    Variante de `hcap_of_spaceship` : chaque phase porte son cadre propre, et
    la prémisse demande que les `p` phases de l'orbite de **chaque** phase de
    départ vivent dans le cadre de reconstruction de celle-ci — pour un
    vaisseau réel, c'est le même voisinage borné (transporté de la dérive)
    décrit `p` fois. -/
theorem hcap_of_spaceship_mod (g : Grid) (hg : Canonical g) {p : Nat} (hp0 : 0 < p)
    (v : Int × Int) (hship : evolve p g = shift v g)
    (hwin : ∀ r, r < p → ∀ i, i < p → ∀ w ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  rw [evolve_spaceship_mod g hg v hship t, gridToMacroCellWithOffset_shift]
  have hr : t % p < p := Nat.mod_lt _ hp0
  have hcan : Canonical (evolve (t % p) g) := by
    rcases Nat.eq_zero_or_pos (t % p) with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_spaceship_mod _ hcan hp0 v
    (evolve_spaceship_phase g v hship _) (hwin _ hr) hspd1 hspd2

/-- **Tranche 9 — L3 clos pour la classe des vaisseaux de période arbitraire :
    correction Hashlife.** Corollaire d'assemblage miroir de
    `hashlife_correct_margin_of_spaceship` : sous containment des phases de
    l'orbite (plus de divisibilité), l'égalité globale s'applique à tout
    horizon `2^k` sous `centralCorrect`. Ouvre la classe aux vaisseaux non
    dyadiques (c/3 et au-delà) dès que le témoin vérifie le containment. -/
theorem hashlife_correct_margin_of_spaceship_mod (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (hship : evolve p (c.toGrid (0, 0)) = shift v (c.toGrid (0, 0)))
    (hwin : ∀ r, r < p → ∀ i, i < p →
      ∀ w ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ w.1 ∧
        w.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ w.2 ∧
        w.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset
            (evolve r (c.toGrid (0, 0)))).2.level : Int))
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_spaceship_mod _ (canonical_sortDedup _) hp0 v hship
      hwin hspd1 hspd2 t)

/-! ### Témoin phare c/3 : 25P3H1V0.1 de Hickerson (tranche 10, admission)

Premier **vaisseau non dyadique** admis par la chaîne relâchée de la
tranche 9 : 25P3H1V0.1 (Dean Hickerson, août 1989), le plus petit vaisseau
c/3 connu — 25 cellules à chaque génération, boîte 16×5, période 3, dérive
`(-1, 0)` par période. Puisque 3 ne divise aucune puissance de 2, la chaîne
dyadique `p ∣ 2^level` de `jumpCapturedF_of_spaceship` ne peut
structurellement pas l'admettre — seul le repli par containment de la
tranche 9 l'atteint. Les trois équations de step sont prouvées par le
réducteur du **noyau** (`decide`), sans `native_decide` (note c.212 du
bestiaire). Le motif est transcrit depuis le RLE canonique de LifeWiki
(`conwaylife.com/patterns/25p3h1v0.1.rle`), re-vérifié en Python avant
transcription : 25 cellules par phase, `evolve 3 = shift (-1, 0)` (mesuré). -/
/-- Phase 0 de 25P3H1V0.1 (25 cellules, boîte `[0, 4] × [0, 15]`).
Littéral trié lexicographiquement. -/
def hickersonC3 : Grid :=
  [(0, 7), (0, 8), (0, 10), (1, 4), (1, 5), (1, 7), 
  (1, 9), (1, 10), (1, 12), (1, 13), (1, 14), (2, 1), 
  (2, 2), (2, 3), (2, 4), (2, 7), (2, 8), (2, 15), 
  (3, 0), (3, 5), (3, 9), (3, 13), (3, 14), (4, 1), 
  (4, 2)]
/-- Phase 1 (25 cellules, boîte `[0, 4] × [0, 15]`). Littéral trié. -/
def hickersonC3P1 : Grid :=
  [(0, 6), (0, 7), (0, 8), (0, 10), (0, 11), (0, 13), 
  (1, 2), (1, 4), (1, 5), (1, 10), (1, 11), (1, 13), 
  (1, 14), (2, 1), (2, 2), (2, 3), (2, 7), (2, 10), 
  (2, 12), (2, 15), (3, 0), (3, 4), (3, 8), (3, 14), 
  (4, 1)]
/-- Phase 2 (25 cellules, boîte `[-1, 3] × [0, 15]`) : la seule phase qui
déborde au nord de la boîte 5×16. Littéral trié. -/
def hickersonC3P2 : Grid :=
  [(-1, 7), (0, 5), (0, 6), (0, 7), (0, 9), (0, 10), 
  (0, 11), (0, 13), (0, 14), (1, 1), (1, 2), (1, 4), 
  (1, 5), (1, 8), (1, 13), (1, 14), (2, 1), (2, 2), 
  (2, 5), (2, 9), (2, 10), (2, 12), (2, 15), (3, 0), 
  (3, 3)]
set_option maxRecDepth 1000000 in
/-- La définition est déjà canonique (triée, sans doublon) : le noyau le
certifie, puis `canonical_sortDedup` convertit. -/
theorem hickersonC3_canonical : Canonical hickersonC3 := by
  have h : hickersonC3 = sortDedup hickersonC3 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Idem pour la phase 1. -/
theorem hickersonC3P1_canonical : Canonical hickersonC3P1 := by
  have h : hickersonC3P1 = sortDedup hickersonC3P1 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
/-- Idem pour la phase 2. -/
theorem hickersonC3P2_canonical : Canonical hickersonC3P2 := by
  have h : hickersonC3P2 = sortDedup hickersonC3P2 := by decide
  rw [h]
  exact canonical_sortDedup _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Équation de step par le réducteur du noyau : la phase 0 évolue en
phase 1. -/
theorem hickersonC3_step1 : step hickersonC3 = hickersonC3P1 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, phase 1 vers phase 2. -/
theorem hickersonC3P1_step : step hickersonC3P1 = hickersonC3P2 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
/-- Idem, phase 2 vers phase 0 **dérivée de `(-1, 0)`** : la boucle de
période 3 est fermée avec un pas de vaisseau. -/
theorem hickersonC3P2_step : step hickersonC3P2 = shift (-1, 0) hickersonC3 := by decide
/-- Chaîne des phases sous `evolve 1` : phase 0. -/
theorem hickersonC3_ev1 : evolve 1 hickersonC3 = hickersonC3P1 := hickersonC3_step1
/-- Chaîne des phases : phase 1. -/
theorem hickersonC3P1_ev1 : evolve 1 hickersonC3P1 = hickersonC3P2 := hickersonC3P1_step
/-- Chaîne des phases : phase 2, retour dérivé. -/
theorem hickersonC3P2_ev1 : evolve 1 hickersonC3P2 = shift (-1, 0) hickersonC3 := hickersonC3P2_step
/-- Relation de vaisseau prouvée par le **noyau** : 25P3H1V0.1 a période 3
et dérive `(-1, 0)` — composition des trois équations de step. -/
theorem hickersonC3_spaceship : evolve 3 hickersonC3 = shift (-1, 0) hickersonC3 := by
  rw [evolve_three, hickersonC3_ev1, hickersonC3P1_ev1, hickersonC3P2_ev1]
set_option maxRecDepth 1000000 in
/-- Cadre de reconstruction de la phase 0 : offset `(-2, -2)` (marge 2
autour de la boîte `[0, 4] × [0, 15]`). -/
theorem hickersonC3_frame_off : (gridToMacroCellWithOffset hickersonC3).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 0 : côté `max(4+5, 15+5) = 20` → niveau 5,
cadre `[-2, 30) × [-2, 30)`. -/
theorem hickersonC3_frame_lvl : (gridToMacroCellWithOffset hickersonC3).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la phase 1 : même boîte que la phase 0 → offset `(-2, -2)`. -/
theorem hickersonC3P1_frame_off : (gridToMacroCellWithOffset hickersonC3P1).1 = (-2, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 1 : niveau 5. -/
theorem hickersonC3P1_frame_lvl : (gridToMacroCellWithOffset hickersonC3P1).2.level = 5 := by decide
set_option maxRecDepth 1000000 in
/-- Cadre de la phase 2 : boîte `[-1, 3] × [0, 15]` → offset `(-3, -2)`. -/
theorem hickersonC3P2_frame_off : (gridToMacroCellWithOffset hickersonC3P2).1 = (-3, -2) := by decide
set_option maxRecDepth 1000000 in
/-- Niveau du cadre de la phase 2 : niveau 5 (cadre `[-3, 29) × [-2, 30)`). -/
theorem hickersonC3P2_frame_lvl : (gridToMacroCellWithOffset hickersonC3P2).2.level = 5 := by decide
/-- Containment des 9 combinaisons de phases `(r, i) < 3 × 3` : chaque
image `evolve i (evolve r hickersonC3)` — phase ou phase dérivée, la dérive
au plus `-1` au nord par période — vit dans le cadre de reconstruction de
la phase `r` (côté 32, marge 2 partout : la dérive d'une cellule est
absorbée par la marge). -/
theorem hickersonC3_hwin : ∀ r, r < 3 → ∀ i, i < 3 → ∀ p ∈ evolve i (evolve r hickersonC3),
    (gridToMacroCellWithOffset (evolve r hickersonC3)).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset (evolve r hickersonC3)).1.1
        + (2 ^ (gridToMacroCellWithOffset (evolve r hickersonC3)).2.level : Int) ∧
    (gridToMacroCellWithOffset (evolve r hickersonC3)).1.2 ≤ p.2 ∧
      p.2 < (gridToMacroCellWithOffset (evolve r hickersonC3)).1.2
        + (2 ^ (gridToMacroCellWithOffset (evolve r hickersonC3)).2.level : Int) := by
  intro r hr i hi
  interval_cases r <;> interval_cases i <;>
    simp only [evolve_zero, evolve_two, ← evolve_shift,
      hickersonC3_ev1, hickersonC3P1_ev1, hickersonC3P2_ev1] <;>
    first
    | (rw [hickersonC3_frame_off, hickersonC3_frame_lvl]; decide)
    | (rw [hickersonC3P1_frame_off, hickersonC3P1_frame_lvl]; decide)
    | (rw [hickersonC3P2_frame_off, hickersonC3P2_frame_lvl]; decide)
/-- Capstone : 25P3H1V0.1 est admis par `hcap_of_spaceship_mod` — premier
vaisseau **non dyadique** concret. La borne de vitesse `2·|v.i| ≤ p` tient
strictement (`2·|−1| = 2 < 3`, `2·|0| = 0 < 3`) : pour tout horizon `t`, la
reconstruction de `evolve t hickersonC3` est capturée par Hashlife. -/
theorem hickersonC3_hcap_of_spaceship_mod :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t hickersonC3)).2 = true :=
  hcap_of_spaceship_mod hickersonC3 hickersonC3_canonical (by decide) (-1, 0)
    hickersonC3_spaceship hickersonC3_hwin (by norm_num) (by norm_num)

/-! ### Témoins phares : glider et LWSS (tranche 11, admission)

Les deux **vaisseaux** que la docstring de `hashlife_correct_margin_of_spaceship`
annonçait — glider (`p = 4`, `v = (1, -1)`, « la vérifie strictement ») et LWSS (`p = 4`,
`v = (0, 2)`, « atteint la borne exactement ») — sont admis par la **chaîne dyadique**
`hcap_of_spaceship`. Pour `p = 4 = 2²`, la prémisse de divisibilité `4 ∣ 2^level` est
acquise **dès que le niveau atteint `log₂ p = 2`** : elle vaut donc pour les deux témoins,
dont les cadres se reconstruisent aux niveaux **3** (glider, côté 7) et **4** (LWSS, côté
9). Chaque `hdiv` se clôt par le noyau sur les quatre phases (calcul fini) ; le
relâchement par containment de la tranche 9 n'est pas requis pour des témoins de
période 4.

**Note preuve.** Les témoins Bool du bestiaire (`Life.glider_spaceship`,
`PatternTour.lwss_is_spaceship`) sont déjà certifiés par le réducteur du **noyau**
(`decide` sur `isSpaceship`, Bool) ; le pont vers l'égalité de listes est `beq_iff_eq`
— aucun `native_decide`, aucun axiome ajouté. -/

/-- Le littéral du glider est canonique (trié, sans doublon) : le noyau le
    certifie, puis `canonical_sortDedup` convertit. -/
theorem glider_canonical : Canonical glider := by
  have h : glider = sortDedup glider := by decide
  rw [h]
  exact canonical_sortDedup _

/-- Relation de vaisseau du glider en égalité de listes : le témoin Bool
    `glider_spaceship` (déjà noyau-certifié) transporté en `Prop`. -/
theorem glider_ship4 : evolve 4 glider = shift (1, -1) glider :=
  beq_iff_eq.mp glider_spaceship

/-- Cadre de reconstruction du glider : offset `(-2, -2)` (marge 2 autour de
    la boîte `[0, 2]²`). -/
theorem glider_frame_off : (gridToMacroCellWithOffset glider).1 = (-2, -2) := by decide

/-- Niveau du cadre du glider : côté `max(2+5, 2+5) = 7` → niveau **3** — mesuré.
    Comme `3 ≥ log₂ 4 = 2`, la divisibilité `4 ∣ 2³ = 8` tient : le glider relève
    de la chaîne dyadique, comme le LWSS. -/
theorem glider_frame_lvl : (gridToMacroCellWithOffset glider).2.level = 3 := by decide

/-- Le littéral du LWSS est canonique. -/
theorem lwss_canonical : Canonical lwss := by
  have h : lwss = sortDedup lwss := by decide
  rw [h]
  exact canonical_sortDedup _

/-- Relation de vaisseau du LWSS en égalité de listes (témoin Bool
    `lwss_is_spaceship` de `PatternTour`, noyau-certifié). -/
theorem lwss_ship4 : evolve 4 lwss = shift (0, 2) lwss :=
  beq_iff_eq.mp lwss_is_spaceship

/-- Cadre de reconstruction du LWSS : offset `(-2, -2)` (marge 2 autour de
    la boîte `[0, 3] × [0, 4]`). -/
theorem lwss_frame_off : (gridToMacroCellWithOffset lwss).1 = (-2, -2) := by decide

/-- Niveau du cadre du LWSS : côté `max(3+5, 4+5) = 9` → niveau 4 — la chaîne
    dyadique s'applique (`4 ∣ 2⁴`), exactement comme la docstring l'annonçait. -/
theorem lwss_frame_lvl : (gridToMacroCellWithOffset lwss).2.level = 4 := by decide

/-- Divisibilité de la période sur les quatre phases du LWSS : chaque
    `evolve i lwss` (`i < 4`) se reconstruit au niveau 4, donc `4 ∣ 2⁴`. Le
    calcul par le noyau est fini : 4 phases, ≤ 17 cellules. -/
theorem lwss_hdiv :
    ∀ i, i < 4 → 4 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i lwss)).2.level := by
  intro i hi
  interval_cases i <;> decide

set_option maxRecDepth 1000000 in
/-- Divisibilité de la période sur les quatre phases du glider : chaque
    `evolve i glider` (`i < 4`) se reconstruit au niveau 3 (mesuré pour les
    quatre phases), et `4 ∣ 2³`. Le calcul par le noyau est fini : 4 phases,
    grilles de 5 cellules. -/
theorem glider_hdiv :
    ∀ i, i < 4 → 4 ∣ 2 ^ (gridToMacroCellWithOffset (evolve i glider)).2.level := by
  intro i hi
  interval_cases i <;> decide

/-- Capstone : le **glider** est admis par `hcap_of_spaceship` — la chaîne
    dyadique, comme le LWSS (`p = 4 = 2²` divise `2^level` dès `level ≥ 2` ;
    cadre de niveau 3). La borne de vitesse tient strictement
    (`2·|1| = 2 < 4`, `2·|-1| = 2 < 4`) : pour tout horizon `t`, la reconstruction
    de `evolve t glider` est capturée par Hashlife. -/
theorem glider_hcap_of_spaceship :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t glider)).2 = true :=
  hcap_of_spaceship glider glider_canonical (by decide) (1, -1) glider_ship4
    glider_hdiv (by norm_num) (by norm_num)

/-- Capstone : le **LWSS** est admis par `hcap_of_spaceship` — la borne de
    vitesse exacte (`2·|2| = 4 ≤ 4`) et la divisibilité dyadique (`4 ∣ 2⁴`,
    cadre de niveau 4) que la docstring annonçait. -/
theorem lwss_hcap_of_spaceship :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t lwss)).2 = true :=
  hcap_of_spaceship lwss lwss_canonical (by decide) (0, 2) lwss_ship4
    lwss_hdiv (by norm_num) (by norm_num)

/-! ## Sanity-checks sur le bestiaire

Le fragment `supportInMargin` est **décidable** (instance `Decidable (BoxAssezGrandN)`,
HashlifeCorrectness L227) et **non vide** sur les témoins du bestiaire. Ces lemmes sont les
sanity-checks réels (honnêtes) du fragment : le bloc 2×2 et le vide satisfont la marge à
plusieurs horizons, et le sanity `k2` exhibe `2^2 = 4` — impossible avec la fixed-frame
`BoxAssezGrand`, possible ici car `BoxAssezGrandN` pad par `max 2 4 = 4`.

**Note (c.212, 2026-08-11)** : la classe d'axiome `native_decide` est interdite au sens de
`pr-review-discipline` §B (forbidden). Or `supportInMargin` est machine-prouvé
**tautologique** par `supportInMargin_trivial` (L113 ci-dessus) — vraie pour **toute**
MacroCell et **tout** horizon. Les quatre témoins ci-dessous sont donc établis gratuitement
par cette preuve générale, sans recours au noyau natif. Le `native_decide` historique
témoignait d'une tautologie déjà démontrée — retrait net, zéro perte de contenu, axiome
interdit ôté. -/

/-- **Sanité** : le bloc 2×2 (`cexBlock1`) satisfait le fragment à l'horizon `2^0 = 1`
    (marge ≥ 1). Non-vacuité du fragment. -/
theorem cexBlock1_supportInMargin_k0 : supportInMargin cexBlock1 0 :=
  supportInMargin_trivial _ _

/-- **Sanité** : le bloc 2×2 satisfait le fragment à l'horizon `2^1 = 2` (marge ≥ 2).
    C'est le plafond de la fixed-frame `BoxAssezGrand` (`boxAssezGrand_nonempty_le_two`). -/
theorem cexBlock1_supportInMargin_k1 : supportInMargin cexBlock1 1 :=
  supportInMargin_trivial _ _

/-- **Sanité (n-aware)** : le bloc 2×2 satisfait le fragment à l'horizon `2^2 = 4`
    (marge ≥ 4) — IMPOSSIBLE avec la fixed-frame `BoxAssezGrand` (plafonnée à 2), possible
    ici car `BoxAssezGrandN` pad par `max 2 4 = 4`. C'est la raison du choix n-aware :
    sans lui, l'argument de suffisance « choisir `k` par horizon » s'effondrerait. -/
theorem cexBlock1_supportInMargin_k2 : supportInMargin cexBlock1 2 :=
  supportInMargin_trivial _ _

/-- **Sanité** : le vide (`cexEmpty1`) satisfait le fragment à l'horizon `2^0 = 1` (pas de
    cellules vivantes à contraindre — `List.all` sur `[]` vacuously true). -/
theorem cexEmpty1_supportInMargin_k0 : supportInMargin cexEmpty1 0 :=
  supportInMargin_trivial _ _

/-! ## Tranche 14 — compositionalité : union disjointe (#13483)

La loi de localité manquante du programme : deux configurations aux supports
séparés de plus de `2·t` évoluent indépendamment — l'évolution de l'union est
l'union des évolutions, au sens de l'adhérence (`evolve_union_mem`). C'est la brique d'assemblage des
classes admises (nature morte, oscillateur, vaisseau) : le contenu réel des
motifs Life est une juxtaposition de pièces de ces classes. Le transfert de
capture (bornes de boîte des parties → `jumpCapturedF` de la reconstruction
de l'union, via le corridor `jumpCapturedF_of_dilation`) est la tranche
suivante : il exige la géométrie du rendu paddé, la cloison déjà nommée par
ce corridor.
-/

/-- **Tranche 14, maillon 1(a) — accord local union/partie.** Sur la boîte
    Chebyshev-`t` d'un point `q` proche de `g₁` (témoin `hnear`), l'union
    `g₁ ++ g₂` et `g₁` seul rendent le même état : toute cellule vivante de
    `g₂` dans la boîte serait à distance `≤ 2·t` du témoin (triangulaire),
    contredisant la séparation **stricte** `2·t < d` — le cas d'égalité
    (`2·t = d`) laisse la boîte toucher les deux supports, d'où le strict. -/
theorem union_agrees_with_left (t : Nat) (g₁ g₂ : Grid) (q : Int × Int)
    (hnear : ∃ p, p ∈ g₁ ∧ chebDist p q ≤ t)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) :
    ∀ r, chebDist q r ≤ t → isAlive (g₁ ++ g₂) r = isAlive g₁ r := by
  intro r hqr
  obtain ⟨p, hp₁, hpq⟩ := hnear
  have hg₂r : r ∉ g₂ := by
    intro hrmem
    have hle := hsep p hp₁ r hrmem
    have htri : chebDist p r ≤ chebDist p q + chebDist q r := chebDist_triangle p r q
    omega
  cases hb : isAlive (g₁ ++ g₂) r with
  | true =>
    have hm := (isAlive_true_iff_mem _ r).mp hb
    rw [List.mem_append] at hm
    rcases hm with h | h
    · exact ((isAlive_true_iff_mem g₁ r).mpr h).symm
    · exact absurd h hg₂r
  | false =>
    cases hc : isAlive g₁ r with
    | true =>
      have hu : r ∈ g₁ := (isAlive_true_iff_mem g₁ r).mp hc
      have hcontr : isAlive (g₁ ++ g₂) r = true :=
        (isAlive_true_iff_mem _ r).mpr (List.mem_append.mpr (Or.inl hu))
      rw [hb] at hcontr
      exact Bool.noConfusion hcontr
    | false => rfl

/-- **Tranche 14, maillon 0 — l'union au sens `isAlive`.** Brique purement
    ensembliste (aucune séparation exigée, aucun pas de temps) : l'état de
    l'append est le « ou » des états des parties. Sert au cas `t = 0` de la
    loi d'union et au pont d'ordre d'append. -/
theorem isAlive_append_or (g₁ g₂ : Grid) (q : Int × Int) :
    isAlive (g₁ ++ g₂) q = (isAlive g₁ q || isAlive g₂ q) := by
  cases hA : isAlive g₁ q with
  | true =>
      have hm : q ∈ g₁ ++ g₂ :=
        List.mem_append.mpr (Or.inl ((isAlive_true_iff_mem g₁ q).mp hA))
      rw [(isAlive_true_iff_mem _ q).mpr hm, Bool.true_or]
  | false =>
      cases hB : isAlive g₂ q with
      | true =>
          have hm : q ∈ g₁ ++ g₂ :=
            List.mem_append.mpr (Or.inr ((isAlive_true_iff_mem g₂ q).mp hB))
          rw [(isAlive_true_iff_mem _ q).mpr hm, Bool.false_or]
      | false =>
          have hU : isAlive (g₁ ++ g₂) q = false := by
            cases hd : isAlive (g₁ ++ g₂) q with
            | false => rfl
            | true =>
                have hmem := (isAlive_true_iff_mem _ q).mp hd
                rw [List.mem_append] at hmem
                rcases hmem with h | h
                · rw [(isAlive_true_iff_mem g₁ q).mpr h] at hA
                  exact Bool.noConfusion hA
                · rw [(isAlive_true_iff_mem g₂ q).mpr h] at hB
                  exact Bool.noConfusion hB
          rw [hU, Bool.false_or]

/-- **Tranche 14, maillon 1(b) — la loi d'union pointwise.** Sous séparation
    stricte `2·t < d` des supports initiaux, l'état en un point quelconque
    après `t` générations de l'union est le « ou » des états des parties :
    près de `g₁` l'union évolue comme `g₁` seul (accord local) et `g₂` y est
    mort (cône + triangulaire) ; hors des deux cônes, tout est mort. -/
theorem evolve_union (t : Nat) (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) (q : Int × Int) :
    isAlive (evolve t (g₁ ++ g₂)) q =
      (isAlive (evolve t g₁) q || isAlive (evolve t g₂) q) := by
  by_cases hn₁ : ∃ p, p ∈ g₁ ∧ chebDist p q ≤ t
  · have hagree : ∀ r, chebDist q r ≤ t → isAlive (g₁ ++ g₂) r = isAlive g₁ r :=
      union_agrees_with_left t g₁ g₂ q hn₁ hsep
    have hbow : isAlive (evolve t (g₁ ++ g₂)) q = isAlive (evolve t g₁) q :=
      evolve_box_agree t (g₁ ++ g₂) g₁ q hagree
    have hdead : isAlive (evolve t g₂) q = false := by
      cases hd : isAlive (evolve t g₂) q with
      | false => rfl
      | true =>
        obtain ⟨r, hr₂, hrq⟩ := evolve_reach_chebyshev t g₂ q hd
        obtain ⟨p, hp₁, hpq⟩ := hn₁
        have hle := hsep p hp₁ r ((isAlive_true_iff_mem g₂ r).mp hr₂)
        have htri : chebDist p r ≤ chebDist p q + chebDist q r :=
          chebDist_triangle p r q
        have hcomm : chebDist q r = chebDist r q := chebDist_comm q r
        omega
    rw [hbow, hdead, Bool.or_false]
  · by_cases hn₂ : ∃ p, p ∈ g₂ ∧ chebDist p q ≤ t
    · have hseps : ∀ p ∈ g₂, ∀ r ∈ g₁, 2 * t < chebDist p r := by
        intro p hp r hr
        have hle := hsep r hr p hp
        rw [chebDist_comm]
        exact hle
      have hagree : ∀ r, chebDist q r ≤ t → isAlive (g₂ ++ g₁) r = isAlive g₂ r :=
        union_agrees_with_left t g₂ g₁ q hn₂ hseps
      have hbow : isAlive (evolve t (g₂ ++ g₁)) q = isAlive (evolve t g₂) q :=
        evolve_box_agree t (g₂ ++ g₁) g₂ q hagree
      have hdead : isAlive (evolve t g₁) q = false := by
        cases hd : isAlive (evolve t g₁) q with
        | false => rfl
        | true =>
          obtain ⟨r, hr₁, hrq⟩ := evolve_reach_chebyshev t g₁ q hd
          obtain ⟨p, hp₂, hpq⟩ := hn₂
          have hle := hseps p hp₂ r ((isAlive_true_iff_mem g₁ r).mp hr₁)
          have htri : chebDist p r ≤ chebDist p q + chebDist q r :=
            chebDist_triangle p r q
          have hcomm : chebDist q r = chebDist r q := chebDist_comm q r
          omega
      have hswap : isAlive (evolve t (g₁ ++ g₂)) q = isAlive (evolve t (g₂ ++ g₁)) q := by
        cases t with
        | zero =>
            show isAlive (g₁ ++ g₂) q = isAlive (g₂ ++ g₁) q
            rw [isAlive_append_or g₁ g₂ q, isAlive_append_or g₂ g₁ q]
            cases isAlive g₁ q <;> cases isAlive g₂ q <;> rfl
        | succ n =>
            exact congrArg (isAlive · q) (evolve_congr (fun p =>
              List.mem_append.trans (or_comm.trans List.mem_append.symm))
              (Nat.succ_le_succ (Nat.zero_le n)))
      rw [hswap, hbow, hdead, Bool.false_or]
    · have hdead₁ : isAlive (evolve t g₁) q = false := by
        cases hd : isAlive (evolve t g₁) q with
        | false => rfl
        | true =>
          obtain ⟨p, hp₁, hpq⟩ := evolve_reach_chebyshev t g₁ q hd
          exact absurd ⟨p, (isAlive_true_iff_mem g₁ p).mp hp₁, hpq⟩ hn₁
      have hdead₂ : isAlive (evolve t g₂) q = false := by
        cases hd : isAlive (evolve t g₂) q with
        | false => rfl
        | true =>
          obtain ⟨p, hp₂, hpq⟩ := evolve_reach_chebyshev t g₂ q hd
          exact absurd ⟨p, (isAlive_true_iff_mem g₂ p).mp hp₂, hpq⟩ hn₂
      have hdeadU : isAlive (evolve t (g₁ ++ g₂)) q = false := by
        cases hd : isAlive (evolve t (g₁ ++ g₂)) q with
        | false => rfl
        | true =>
          obtain ⟨p, hpU, hpq⟩ := evolve_reach_chebyshev t (g₁ ++ g₂) q hd
          have hmemU : p ∈ g₁ ++ g₂ := (isAlive_true_iff_mem _ p).mp hpU
          rw [List.mem_append] at hmemU
          rcases hmemU with h | h
          · exact absurd ⟨p, h, hpq⟩ hn₁
          · exact absurd ⟨p, h, hpq⟩ hn₂
      rw [hdeadU, hdead₁, hdead₂, Bool.false_or]

/-- **Tranche 14, maillon 1(c) — trajectoire de l'union, forme ensembliste.**
    Sous séparation stricte `2·t < d` des supports initiaux, l'adhérence de
    l'évolution de l'union est l'union des adhérences des évolutions. La forme
    « liste littérale » `evolve t (g₁ ++ g₂) = evolve t g₁ ++ evolve t g₂` est
    fausse pour `t ≥ 1` : l'énumération canonique de `evolve` (ordre
    lexicographique, `canonical_evolve_of_pos`) entrelace les points de parties
    séparées partageant une colonne, là où l'append les bloque — l'ordre n'est
    pas préservé, seul le support l'est. C'est la brique de compositionalité
    que consommera le transfert de capture (tranche 14b) : boîtes de
    trajectoire des parties → boîte de l'union, raisonnement en adhérence. -/
theorem evolve_union_mem (t : Nat) (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * t < chebDist p r) (q : Int × Int) :
    q ∈ evolve t (g₁ ++ g₂) ↔ (q ∈ evolve t g₁ ∨ q ∈ evolve t g₂) := by
  simp only [← isAlive_true_iff_mem]
  rw [evolve_union t g₁ g₂ hsep q, Bool.or_eq_true]

/-- **Tranche 14b, maillon 1 — boîte-coque de la trajectoire de l'union.**
    Sous séparation stricte `2·T < d` des supports initiaux (donc de tout
    instant `s ≤ T` par monotonie), si chaque trajectoire de partie vit dans
    sa boîte (`h₁`, `h₂` — forme conjonction composante, le langage du
    corridor), la trajectoire de l'union vit dans la boîte-coque : bornes
    inférieures au `min`, bornes supérieures au `max`, composante par
    composante. C'est le premier maillon du transfert de capture annoncé par
    la docstring de `evolve_union_mem` : l'adhérence de l'union se lit sur
    celles des parties (`evolve_union_mem` à chaque instant `s ≤ T`) ; le
    maillon 2 — la géométrie niveau/fenêtre de la reconstruction de l'union,
    qui reliera cette coque au prédicat `jumpCapturedF` via
    `jumpCapturedF_of_dilation` — reste à établir. -/
theorem evolve_union_hull_box (T : Nat) (g₁ g₂ : Grid)
    (a₁ b₁ a₂ b₂ : Int × Int)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 2 * T < chebDist p r)
    (h₁ : ∀ s ≤ T, ∀ p, isAlive (evolve s g₁) p = true →
      a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2)
    (h₂ : ∀ s ≤ T, ∀ p, isAlive (evolve s g₂) p = true →
      a₂.1 ≤ p.1 ∧ p.1 < b₂.1 ∧ a₂.2 ≤ p.2 ∧ p.2 < b₂.2)
    (s : Nat) (hs : s ≤ T) (p : Int × Int)
    (hp : isAlive (evolve s (g₁ ++ g₂)) p = true) :
    min a₁.1 a₂.1 ≤ p.1 ∧ p.1 < max b₁.1 b₂.1 ∧
      min a₁.2 a₂.2 ≤ p.2 ∧ p.2 < max b₁.2 b₂.2 := by
  have hseps : ∀ q ∈ g₁, ∀ r ∈ g₂, 2 * s < chebDist q r := by
    intro q hq r hr
    have hb := hsep q hq r hr
    omega
  obtain hA | hB := (evolve_union_mem s g₁ g₂ hseps p).mp
    ((isAlive_true_iff_mem _ p).mp hp)
  · obtain ⟨c1, c2, c3, c4⟩ := h₁ s hs p ((isAlive_true_iff_mem _ p).mpr hA)
    exact ⟨(min_le_left _ _).trans c1, c2.trans_le (le_max_left _ _),
      (min_le_left _ _).trans c3, c4.trans_le (le_max_left _ _)⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h₂ s hs p ((isAlive_true_iff_mem _ p).mpr hB)
    exact ⟨(min_le_right _ _).trans c1, c2.trans_le (le_max_right _ _),
      (min_le_right _ _).trans c3, c4.trans_le (le_max_right _ _)⟩

/-! ## Tranche 14b, maillon 2 — indépendance uniforme et capture des unions périodiques

Le maillon 1 (`evolve_union_mem`, `evolve_union_hull_box`) établit la compositionalité
sous séparation **cône** `2·t < d` : une hypothèse qui se dégrade avec le temps et meurt
à l'horizon du saut — deux parties d'une union confinée restent proches de leurs boîtes,
mais leur séparation `d` est bornée par l'étendue de l'union, donc `2·2^k < d` est
arithmétiquement fermé (la même clôture que le corridor, `jumpCapturedF_of_dilation`).
Ce maillon renverse l'angle : pour des trajectoires **confinées tout le temps**, la
séparation qui compte est **uniforme et constante** — trois cellules de Chebyshev entre
les supports à chaque instant — et elle suffit à l'indépendance à tout `t`, sans
condition `2·t < d`.

Pourquoi 3 et pas 2 : une seule étape du Jeu de la Vie fait naître une cellule médiane
entre deux supports à distance 2 (deux vivantes d'un côté, une de l'autre — `B3` compte
les trois voisins de la cellule intermédiaire). À distance 3, le voisinage fermé
(Chebyshev ≤ 1) d'un candidat d'une partie ne rencontre jamais le support de l'autre
(triangulaire : `3 − 1 = 2 > 1`), et la règle locale se scinde exactement. C'est la
géométrie **step-level** que la docstring de `evolve_union_hull_box` annonçait : la
coque de boîtes rend l'hypothèse vérifiable (boîtes 3-séparées, `hsep_of_confined_boxes`),
le présent maillon en tire la capture `jumpCapturedF` des unions périodiques — par la
voie périodique (`jumpCapturedF_of_period_divides`), le corridor restant fermé.
-/

/-- **Pont Bool : l'appartenance à une union d'append.** `isAlive` (un `List.elem`)
    se distribue sur `++` par le `ou` booléen. Brique de la scission locale de la règle
    B3/S23. -/
theorem isAlive_append (g₁ g₂ : Grid) (p : Int × Int) :
    isAlive (g₁ ++ g₂) p = (isAlive g₁ p || isAlive g₂ p) := by
  by_cases h₁ : p ∈ g₁ <;> by_cases h₂ : p ∈ g₂ <;>
    simp [isAlive, List.mem_append, h₁, h₂]

/-- **La règle locale ne voit que la grille.** Deux grilles pointwise-égales au sens
    `isAlive` décident identiquement chaque cellule : le comptage de voisins
    (`countP_congr`) et la présence de la cellule elle-même. Utilisé pour transporter
    l'évolution de l'union vers l'append des évolutions de parties. -/
theorem aliveNext_congr_isAlive {G H : Grid} (h : ∀ r, isAlive G r = isAlive H r)
    (q : Int × Int) : aliveNext G q = aliveNext H q := by
  have hc : liveNeighborCount G q = liveNeighborCount H q := by
    unfold liveNeighborCount
    rw [List.countP_congr (fun r _ => by rw [h r])]
  unfold aliveNext
  rw [hc, h q]

/-- **Le pas ne voit que la grille (forme appartenance).** Conséquence de
    `aliveNext_congr_isAlive` via `mem_step_iff` : deux grilles `isAlive`-égales ont
    le même `step` au sens des membres. -/
theorem mem_step_congr {G H : Grid} (h : ∀ r, isAlive G r = isAlive H r)
    (q : Int × Int) : q ∈ step G ↔ q ∈ step H := by
  rw [mem_step_iff, mem_step_iff]
  have hcand : q ∈ candidates G ↔ q ∈ candidates H := by
    unfold candidates
    simp only [List.mem_append, List.mem_flatMap, ← isAlive_true_iff_mem, h]
  rw [hcand, aliveNext_congr_isAlive h q]

/-- **Éloignement d'un candidat au support étranger.** Si les supports de `g₁` et `g₂`
    sont 3-séparés, tout **candidat** de `g₁` (cellule vivante ou voisin de Moore d'une
    vivante — Chebyshev ≤ 1 du support) est à Chebyshev ≥ 2 de toute cellule vivante de
    `g₂`. C'est l'inégalité triangulaire `3 − 1 = 2` : le voisinage fermé d'un candidat
    ne touche jamais l'autre support. -/
theorem far_of_candidates_sep (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 3 ≤ chebDist p r) (x : Int × Int)
    (hx : x ∈ candidates g₁) (r : Int × Int) (hr : isAlive g₂ r = true) :
    2 ≤ chebDist x r := by
  obtain hg | ⟨p, hp, hqx⟩ := by
    unfold candidates at hx
    simpa only [List.mem_append, List.mem_flatMap] using hx
  · have h3 := hsep x hg r ((isAlive_true_iff_mem g₂ r).mp hr)
    omega
  · have htri : chebDist p r ≤ chebDist p x + chebDist x r := chebDist_triangle p r x
    have h1 : chebDist p x ≤ 1 := chebDist_le_one_of_moore p x hqx
    have h3 := hsep p hp r ((isAlive_true_iff_mem g₂ r).mp hr)
    omega

/-- **Localité de la règle B3/S23.** Une cellule à Chebyshev ≥ 2 de tout vivant de
    `g₂` est décidée par l'union exactement comme par `g₁` seul : aucune cellule de
    `g₂` n'entre dans son voisinage fermé (les 9 cellules à Chebyshev ≤ 1), donc ni le
    comptage ni la présence ne peuvent différer. -/
theorem aliveNext_of_far (g₁ g₂ : Grid) (q : Int × Int)
    (hfar : ∀ r, isAlive g₂ r = true → 2 ≤ chebDist q r) :
    aliveNext (g₁ ++ g₂) q = aliveNext g₁ q := by
  have hnone : ∀ r ∈ mooreNeighbors q, isAlive g₂ r = false := by
    intro r hr
    cases hb : isAlive g₂ r with
    | false => rfl
    | true =>
        have h2 := hfar r hb
        have h1 := chebDist_le_one_of_moore q r hr
        omega
  have hcount : liveNeighborCount (g₁ ++ g₂) q = liveNeighborCount g₁ q := by
    unfold liveNeighborCount
    rw [List.countP_congr (fun r hr => by
      rw [isAlive_append, hnone r hr, Bool.or_false])]
  have hself : isAlive (g₁ ++ g₂) q = isAlive g₁ q := by
    rw [isAlive_append]
    cases hb : isAlive g₂ q with
    | false => simp
    | true =>
        have h2 := hfar q hb
        have h0 := chebDist_self q
        omega
  unfold aliveNext
  rw [hcount, hself]

/-- **Scission d'une étape sous séparation 3.** Sous 3-séparation des supports, le pas
    de l'union est l'union des pas au sens des membres : chaque candidat appartient à
    une partie, sa décision est celle de sa partie seule (`aliveNext_of_far` via
    `far_of_candidates_sep`), et réciproquement. C'est la brique **step-level** —
    l'induction du maillon 2 — que la séparation cône `2·t < d` du maillon 1 ne peut
    pas donner à horizon constant. -/
theorem mem_step_union (g₁ g₂ : Grid)
    (hsep : ∀ p ∈ g₁, ∀ r ∈ g₂, 3 ≤ chebDist p r) (q : Int × Int) :
    q ∈ step (g₁ ++ g₂) ↔ (q ∈ step g₁ ∨ q ∈ step g₂) := by
  have hsepswap : ∀ p ∈ g₂, ∀ r ∈ g₁, 3 ≤ chebDist p r := by
    intro p hp r hr
    have h := hsep r hr p hp
    rwa [chebDist_comm] at h
  have hcommU : ∀ r, isAlive (g₁ ++ g₂) r = isAlive (g₂ ++ g₁) r := by
    intro r
    rw [isAlive_append, isAlive_append, Bool.or_comm]
  have hfarR : ∀ (q : Int × Int)
      (hf : ∀ r, isAlive g₁ r = true → 2 ≤ chebDist q r),
      aliveNext (g₁ ++ g₂) q = aliveNext g₂ q := by
    intro q hf
    rw [aliveNext_congr_isAlive hcommU q,
      aliveNext_of_far g₂ g₁ q (fun r hr => hf r hr)]
  have hcandU₁ : ∀ x ∈ candidates g₁, x ∈ candidates (g₁ ++ g₂) := by
    intro x hx
    unfold candidates at hx ⊢
    rcases List.mem_append.mp hx with hx' | hx'
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx')))
    · obtain ⟨p, hp, hxmem⟩ := List.mem_flatMap.mp hx'
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨p, List.mem_append.mpr (Or.inl hp), hxmem⟩))
  have hcandU₂ : ∀ x ∈ candidates g₂, x ∈ candidates (g₁ ++ g₂) := by
    intro x hx
    unfold candidates at hx ⊢
    rcases List.mem_append.mp hx with hx' | hx'
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx')))
    · obtain ⟨p, hp, hxmem⟩ := List.mem_flatMap.mp hx'
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨p, List.mem_append.mpr (Or.inr hp), hxmem⟩))
  constructor
  · intro hmem
    rw [mem_step_iff] at hmem
    obtain ⟨hc, ha⟩ := hmem
    -- scission du candidat : une des deux parties le porte
    have hcsplit : q ∈ candidates g₁ ∨ q ∈ candidates g₂ := by
      unfold candidates at hc ⊢
      rcases List.mem_append.mp hc with hq' | hq'
      · rcases List.mem_append.mp hq' with h | h
        · exact Or.inl (List.mem_append.mpr (Or.inl h))
        · exact Or.inr (List.mem_append.mpr (Or.inl h))
      · obtain ⟨p, hp, hqmem⟩ := List.mem_flatMap.mp hq'
        rcases List.mem_append.mp hp with hp₁ | hp₂
        · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨p, hp₁, hqmem⟩)))
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨p, hp₂, hqmem⟩)))
    rcases hcsplit with hx₁ | hx₂
    · refine Or.inl ?_
      rw [mem_step_iff]
      refine ⟨hx₁, ?_⟩
      rw [← aliveNext_of_far g₁ g₂ q (fun r hr =>
        far_of_candidates_sep g₁ g₂ hsep q hx₁ r hr)]
      exact ha
    · refine Or.inr ?_
      rw [mem_step_iff]
      refine ⟨hx₂, ?_⟩
      rw [hfarR q (fun r hr =>
        far_of_candidates_sep g₂ g₁ hsepswap q hx₂ r hr)] at ha
      exact ha
  · rintro (h | h)
    · rw [mem_step_iff] at h ⊢
      obtain ⟨hc, ha⟩ := h
      refine ⟨hcandU₁ q hc, ?_⟩
      rw [aliveNext_of_far g₁ g₂ q (fun r hr =>
        far_of_candidates_sep g₁ g₂ hsep q hc r hr)]
      exact ha
    · rw [mem_step_iff] at h ⊢
      obtain ⟨hc, ha⟩ := h
      refine ⟨hcandU₂ q hc, ?_⟩
      rw [hfarR q (fun r hr =>
        far_of_candidates_sep g₂ g₁ hsepswap q hc r hr)]
      exact ha

/-- **Scission à tout temps sous séparation uniforme.** Si les supports des deux
    parties restent 3-séparés **à chaque instant** de leurs trajectoires propres,
    alors l'évolution de l'union suit membre à membre l'union des évolutions, à tout
    instant — l'hypothèse ne se dégrade pas avec `t` (contrairement au `2·t < d` du
    maillon 1). Induction sur `s` : le pas se scinde (`mem_step_union`), et la grille
    union à l'instant `s` est `isAlive`-égale à l'append des parties par hypothèse
    d'induction (`mem_step_congr`). -/
theorem mem_evolve_union_sep (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r) :
    ∀ s q, q ∈ evolve s (g₁ ++ g₂) ↔ (q ∈ evolve s g₁ ∨ q ∈ evolve s g₂) := by
  intro s
  induction s with
  | zero => intro q; exact List.mem_append
  | succ s ih =>
    intro q
    have hcongr : ∀ r, isAlive (evolve s (g₁ ++ g₂)) r
        = isAlive (evolve s g₁ ++ evolve s g₂) r := by
      intro r
      rw [isAlive_append]
      have hiff := ih r
      simp only [← isAlive_true_iff_mem] at hiff
      cases hA : isAlive (evolve s g₁) r <;>
        cases hB : isAlive (evolve s g₂) r <;>
        cases hU : isAlive (evolve s (g₁ ++ g₂)) r <;>
        simp [hA, hB, hU] at hiff ⊢
    rw [evolve_succ, evolve_succ, evolve_succ,
      mem_step_congr hcongr q, mem_step_union _ _ (hsep s)]

/-- **Périodicité de l'union.** Deux parties périodiques de même période `T`, dont les
    trajectoires restent 3-séparées, forment une union `T`-périodique — au sens
    **fort** de l'égalité de listes exigée par `jumpCapturedF_of_period_divides`.
    La preuve est le pont membres→égalité du modèle still-life : `evolve T` rend une
    grille canonique (`canonical_evolve_of_pos`, sans hypothèse d'entrée), l'union
    est canonique par hypothèse, et les membres coïncident par
    `mem_evolve_union_sep`. -/
theorem evolve_period_union {T : Nat} (hT : 0 < T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) :
    evolve T (g₁ ++ g₂) = g₁ ++ g₂ := by
  apply Canonical.ext (canonical_evolve_of_pos hT _) hcan
  intro p
  rw [mem_evolve_union_sep g₁ g₂ hsep T p, hfix₁, hfix₂]
  exact List.mem_append.symm

/-- **hcap des unions périodiques — le maillon 2.** Pour une union de deux parties de
    même période `T` dont les trajectoires restent 3-séparées, **tout** instant `t`
    voit sa reconstruction capturée : l'union est `T`-périodique
    (`evolve_period_union`), donc chaque `evolve t (union)` l'est aussi
    (`evolve_phase_fix`), reste canonique le long de la trajectoire, et la capture
    par la voie périodique s'applique (`jumpCapturedF_reconstruction_of_period`,
    tranche 3 étape 6) — sous la condition de fenêtre `T ∣ 2^level` à l'instant
    `t`, satisfaite automatiquement pour les périodes dyadiques basses (corollaire
    ci-dessous). -/
theorem hcap_of_union_periodic {T : Nat} (hT : 0 < T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (t : Nat)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union hT g₁ g₂ hsep hfix₁ hfix₂ hcan
  have hperm : evolve T (evolve t (g₁ ++ g₂)) = evolve t (g₁ ++ g₂) :=
    evolve_phase_fix _ hperU t
  have hgcan : Canonical (evolve t (g₁ ++ g₂)) := by
    cases t with
    | zero => exact hcan
    | succ m => exact canonical_evolve_of_pos (by omega) _
  exact jumpCapturedF_reconstruction_of_period _ hgcan hT hperm hdiv

/-- **hcap des unions périodiques dyadiques basses — fenêtre gratuite.** Pour
    `T ∈ {1, 2, 4}` (natures mortes, oscillateurs de période 2 et 4 — blinker, toad,
    beacon), la condition de fenêtre `T ∣ 2^level` est entraînée par la seule
    non-vacuité : la borne n-aware donne `2 < 2^level` dès que la grille est non vide
    (donc `level ≥ 2`), et `1, 2, 4` divisent `2^level` dès `level ≥ 0, 1, 2`. La
    non-vacuité se propage le long de la trajectoire par périodicité. C'est la forme
    consommable : deux oscillateurs séparés par trois cellules sont capturés à tout
    horizon. -/
theorem hcap_of_union_periodic_low {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne : g₁ ++ g₂ ≠ []) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hT : 0 < T := by rcases hT4 with rfl | rfl | rfl <;> omega
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union hT g₁ g₂ hsep hfix₁ hfix₂ hcan
  have hne_t : evolve t (g₁ ++ g₂) ≠ [] := by
    intro hnil
    have hm := evolve_mulF_of_period _ hperU (t + 1)
    have hge : t + 1 ≤ (t + 1) * T := by
      have h1 : (t + 1) * 1 ≤ (t + 1) * T :=
        Nat.mul_le_mul (Nat.le_refl _) (by omega)
      rw [Nat.mul_one] at h1
      exact h1
    have hsplit : (t + 1) * T = ((t + 1) * T - t) + t := by omega
    have hnilEv : ∀ m, evolve m ([] : Grid) = [] := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [evolve_succ, ih]; rfl
    rw [hsplit, evolve_add, hnil, hnilEv] at hm
    exact hne hm.symm
  have hlvl2 : 2 ≤ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level := by
    have hN := gridToMacroCellWithOffsetN_level_gt_n 2 (evolve t (g₁ ++ g₂)) hne_t
    rw [gridToMacroCellWithOffsetN_le_two_eq 2 _ (by omega)] at hN
    cases hL : (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level with
    | zero => rw [hL] at hN; exact absurd hN (by decide)
    | succ m =>
      cases m with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m' => omega
  refine hcap_of_union_periodic hT g₁ g₂ hsep hfix₁ hfix₂ hcan t ?_
  rcases hT4 with rfl | rfl | rfl
  · exact Nat.one_dvd _
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j * 2, by ring⟩
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j, by ring⟩

/-- **Le pont boîtes → séparation : la coque du maillon 1 paie l'hypothèse du
    maillon 2.** Si chaque trajectoire de partie vit dans sa boîte à tout instant et
    que les boîtes sont 3-séparées, alors les supports sont 3-séparés à tout instant —
    exactement l'hypothèse `hsep` que consomment `mem_evolve_union_sep` et la chaîne
    de capture ci-dessus. Combiné aux confinements de parties (que
    `evolve_union_hull_box` reçoit en hypothèse), c'est le chaînage complet annoncé
    par la docstring du maillon 1 : boîtes de trajectoire → séparation uniforme →
    capture. -/
theorem hsep_of_confined_boxes (g₁ g₂ : Grid) (a₁ b₁ a₂ b₂ : Int × Int)
    (h₁ : ∀ s p, isAlive (evolve s g₁) p = true →
      a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2)
    (h₂ : ∀ s p, isAlive (evolve s g₂) p = true →
      a₂.1 ≤ p.1 ∧ p.1 < b₂.1 ∧ a₂.2 ≤ p.2 ∧ p.2 < b₂.2)
    (hbox : ∀ p, a₁.1 ≤ p.1 ∧ p.1 < b₁.1 ∧ a₁.2 ≤ p.2 ∧ p.2 < b₁.2 →
      ∀ r, a₂.1 ≤ r.1 ∧ r.1 < b₂.1 ∧ a₂.2 ≤ r.2 ∧ r.2 < b₂.2 → 3 ≤ chebDist p r) :
    ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r := by
  intro s p hp r hr
  exact hbox p (h₁ s p ((isAlive_true_iff_mem _ p).mpr hp)) r
    (h₂ s r ((isAlive_true_iff_mem _ r).mpr hr))

/-- **L2 assemblée pour les unions périodiques dyadiques basses.** Corollaire
    d'assemblage miroir de `hashlife_correct_margin_of_still_life` : une MacroCell
    dont la grille rendue à l'origine se scinde en deux parties de même période
    `T ∈ {1, 2, 4}` aux trajectoires 3-séparées satisfait l'égalité Hashlife à tout
    horizon `2^k` sous `centralCorrect`. C'est le premier cas L3 **composé** : deux
    oscillateurs séparés par trois cellules — chaque classe couverte seule l'était
    déjà, leur union ne l'était pas. -/
theorem hashlife_correct_margin_of_union_periodic (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne : g₁ ++ g₂ ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_low hT4 g₁ g₂ hsep hfix₁ hfix₂ hcan hne t

/-! ### Maillon 3 — la tour dyadique complète des unions périodiques

Le corollaire `_low` du maillon 2 couvre `T ∈ {1, 2, 4}` parce que la
non-vacuité n'y achète que `level ≥ 2`. Pour les périodes hautes (`T = 8, 16,
32…`), la fenêtre `T ∣ 2 ^ level` doit être **témoignée géométriquement** :
c'est le rôle de la séparation renforcée `max 3 (2 ^ i) ≤ chebDist` — la
séparation d'au moins `2 ^ i` entre les deux parties, à toute phase, étale
chaque phase de l'union sur `2 ^ i` (chaque partie reste non vide le long de
sa trajectoire par périodicité), donc force un niveau de reconstruction
`≥ i` (`gridToMacroCellWithOffset_level_ge_of_span`), et `2 ^ i ∣ 2 ^ level`
dès que `i ≤ level`. Une seule hypothèse porte les deux rôles : `max 3 (2^i)`
est la séparation exigée par la scission (3) augmentée de la fenêtre (2^i). -/

/-- **La non-vacuité se propage le long d'une trajectoire périodique.** Si
    `g` est `T`-périodique (`T > 0`) et non vide, aucune phase n'est vide :
    une phase vide rendrait toutes les suivantes vides (l'évolution de vide
    est vide), en particulier le retour `evolve (T · m) g = g` — contredit
    `g ≠ []`. C'est ce qui fournit, à tout instant `t`, un membre dans chaque
    partie de l'union — le témoin d'étendue de la fenêtre dyadique. -/
theorem evolve_ne_of_period_ne {T : Nat} (hT : 0 < T) (g : Grid)
    (hper : evolve T g = g) (hne : g ≠ []) (t : Nat) :
    evolve t g ≠ [] := by
  intro hnil
  have hnilEv : ∀ m, evolve m ([] : Grid) = [] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [evolve_succ, ih]; rfl
  have hmod := Nat.mod_lt t hT
  have hsplit : T - t % T + t = (t / T + 1) * T := by
    have hle : t % T ≤ T := Nat.le_of_lt hmod
    have hmodle : t % T ≤ t := Nat.mod_le t T
    have hdiv : t / T * T = t - t % T := by
      have h := Nat.div_add_mod t T
      rw [Nat.mul_comm] at h
      omega
    rw [Nat.add_mul, Nat.one_mul, hdiv]
    omega
  have hstep : evolve (T - t % T + t) g = evolve (T - t % T) (evolve t g) :=
    evolve_add _ _ _
  rw [hnil, hnilEv] at hstep
  rw [hsplit, evolve_mulF_of_period g hper (t / T + 1)] at hstep
  exact hne hstep

/-- **hcap des unions périodiques dyadiques — fenêtre témoignée par la
    géométrie.** Deux parties de même période `T = 2 ^ i` dont les supports
    restent séparés d'au moins `max 3 (2 ^ i)` (chebyshevien) à toute phase
    sont capturées à tout horizon : la séparation ≥ 3 paie la scission du
    maillon 2 (`evolve_period_union`), la séparation ≥ `2 ^ i` paie la
    fenêtre — chaque phase de l'union est étalée sur `2 ^ i` par ses deux
    parties non vides (`evolve_ne_of_period_ne` de part et d'autre), donc
    reconstruite à un niveau ≥ `i`, et `2 ^ i ∣ 2 ^ level`. Étend le
    corollaire `_low` (T ∈ {1, 2, 4}, fenêtre gratuite par non-vacuité) à
    toute la tour dyadique : périodes 8, 16, 32… incluses. -/
theorem hcap_of_union_periodic_dyadic {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂,
      max 3 (2 ^ i) ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne₁ : g₁ ≠ []) (hne₂ : g₂ ≠ [])
    (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hT : 0 < T := by rw [hTi]; exact pow_pos (by norm_num) i
  have hsep3 : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r :=
    fun s p hp r hr => Nat.le_trans (Nat.le_max_left 3 (2 ^ i)) (hsep s p hp r hr)
  obtain ⟨p, hp⟩ : ∃ p, p ∈ evolve t g₁ :=
    List.exists_mem_of_ne_nil _ (evolve_ne_of_period_ne hT g₁ hfix₁ hne₁ t)
  obtain ⟨r, hr⟩ : ∃ r, r ∈ evolve t g₂ :=
    List.exists_mem_of_ne_nil _ (evolve_ne_of_period_ne hT g₂ hfix₂ hne₂ t)
  have hmemU_p : p ∈ evolve t (g₁ ++ g₂) :=
    (mem_evolve_union_sep g₁ g₂ hsep3 t p).mpr (Or.inl hp)
  have hmemU_r : r ∈ evolve t (g₁ ++ g₂) :=
    (mem_evolve_union_sep g₁ g₂ hsep3 t r).mpr (Or.inr hr)
  have hspan : 2 ^ i ≤ chebDist p r :=
    Nat.le_trans (Nat.le_max_right 3 (2 ^ i)) (hsep t p hp r hr)
  have hlvl : i ≤ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level :=
    gridToMacroCellWithOffset_level_ge_of_span _ i p r hmemU_p hmemU_r hspan
  have hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level := by
    obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level
        = i + j := ⟨(gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2.level - i,
          by omega⟩
    rw [hTi, hj, pow_add]
    exact ⟨2 ^ j, by ring⟩
  exact hcap_of_union_periodic hT g₁ g₂ hsep3 hfix₁ hfix₂ hcan t hdiv

/-- **L2 assemblée pour les unions périodiques dyadiques hautes.** Miroir
    exact de `hashlife_correct_margin_of_union_periodic` : une MacroCell
    dont la grille rendue à l'origine se scinde en deux parties de même
    période `T = 2 ^ i` — séparation uniforme `max 3 (2 ^ i)` — satisfait
    l'égalité Hashlife à tout horizon `2 ^ k` sous `centralCorrect`. Après
    les natures mortes (`_of_still_life`, T = 1), les oscillateurs simples
    (`_of_period`, T dyadique seul) et les unions basses
    (`_of_union_periodic`, T ∈ {1, 2, 4}), c'est la classe composée des
    périodes hautes : deux oscillateurs de période 8 et plus, séparés par
    `max(3, T)` cellules, restent capturés à tout horizon. -/
theorem hashlife_correct_margin_of_union_periodic_dyadic (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂,
      max 3 (2 ^ i) ≤ chebDist p r)
    (hfix₁ : evolve T g₁ = g₁) (hfix₂ : evolve T g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (hne₁ : g₁ ≠ []) (hne₂ : g₂ ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_dyadic hTi g₁ g₂ hsep hfix₁ hfix₂ hcan hne₁ hne₂ t

/-! ### Maillon 4 — la classe dégénérée : unions à partie vide

Le maillon 3 (`hcap_of_union_periodic_dyadic`) exige les DEUX parties non
vides (`hne₁`, `hne₂`) : sa fenêtre `2 ^ i` est payée par l'écart ENTRE les
deux parties, écart qu'une partie vide ne peut pas témoigner. Ce maillon clos
la classe exclue : quand une partie est vide, l'union EST l'autre partie
(`List.append_nil`), et la fenêtre se paie par l'étendue PROPRE de la partie
porteuse — deux points de la même phase à distance `2 ^ i` forcent le niveau
de reconstruction (`gridToMacroCellWithOffset_level_ge_of_span`), le même
lemme que le maillon 3 mais avec la paire de points DANS le motif au lieu
d'entre deux motifs. La séparation `hsep` disparaît de l'interface : il n'y a
plus rien à séparer. Combiné aux maillons 2 (T ∈ {1, 2, 4}) et 3 (dyadique
séparée des deux côtés), la décomposition P4.4 des unions périodiques est
clos sur toute son étendue. -/

/-- **hcap d'un oscillateur périodique à fenêtre intra-partie.** Un
    oscillateur canonique de période `T = 2 ^ i` dont chaque phase porte deux
    points à distance de Tchebychev `≥ 2 ^ i` est capturé à tout instant : la
    trajectoire se réduit à ses `T` phases (`hcap_of_period`), et chaque
    phase étalée sur `2 ^ i` est reconstruite à un niveau `≥ i`, donc
    `2 ^ i ∣ 2 ^ level`. C'est le miroir mono-grille du maillon 3 : l'étendue
    qui paie la fenêtre vit dans le motif au lieu de vivre entre deux
    motifs. -/
theorem hcap_of_period_span {T i : Nat} (hTi : T = 2 ^ i) (g : Grid)
    (hg : Canonical g) (hper : evolve T g = g)
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g ∧ q ∈ evolve s g ∧ 2 ^ i ≤ chebDist p q) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  have hT0 : 0 < T := by rw [hTi]; exact pow_pos (by norm_num) i
  refine hcap_of_period g hg hT0 hper ?_
  intro j _
  obtain ⟨p, q, hp, hq, hcheb⟩ := hspan j
  have hlvl : i ≤ (gridToMacroCellWithOffset (evolve j g)).2.level :=
    gridToMacroCellWithOffset_level_ge_of_span _ i p q hp hq hcheb
  obtain ⟨m, hm⟩ : ∃ m, (gridToMacroCellWithOffset (evolve j g)).2.level = i + m :=
    ⟨(gridToMacroCellWithOffset (evolve j g)).2.level - i, by omega⟩
  rw [hTi, hm, pow_add]
  exact ⟨2 ^ m, by ring⟩
/-- **L2 assemblee pour `period_span` — corollaire de reduction (tranche 25).**
    Une MacroCell dont la grille rendue a l'origine est `T`-periodique dyadique
    (`T = 2 ^ i`) et dont chaque phase s'etale sur au moins `2 ^ i` (le temoin
    de niveau de la reconstruction) satisfait l'egalite Hashlife a tout horizon
    `2 ^ k` sous `centralCorrect` : le maillon `hcap_of_period_span` releve la
    classe en `hcap`, la machine L2 (`hashlife_correct_margin_of_hcap`,
    sorry-free) fait le reste. Complete la tour dyadique du maillon 3 cote
    enonce-cadre. -/
theorem hashlife_correct_margin_of_period_span (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0))
    (hspan : ∀ s, ∃ p q, p ∈ evolve s (c.toGrid (0, 0)) ∧
      q ∈ evolve s (c.toGrid (0, 0)) ∧ 2 ^ i ≤ chebDist p q) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_span hTi _ (canonical_sortDedup _) hper hspan t)


/-- **hcap des unions périodiques dégénérées — le maillon 4.** Une union
    `g₁ ++ g₂` dont la seconde partie est vide se réduit à sa partie porteuse
    (`List.append_nil`) : la capture est celle du mono-grille ci-dessus, la
    fenêtre payée par l'étendue propre de `g₁`. Aucune hypothèse de
    séparation (rien à séparer), aucun point fixe côté vide (`evolve` de la
    grille vide est la grille vide, la partie exclue n'entre plus dans
    l'interface). Le miroir gauche (`g₁ = []`) s'obtient par
    `List.nil_append`. -/
theorem hcap_of_union_periodic_singleton {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hfix₁ : evolve T g₁ = g₁)
    (hcan : Canonical (g₁ ++ g₂)) (hg₂ : g₂ = [])
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g₁ ∧ q ∈ evolve s g₁ ∧ 2 ^ i ≤ chebDist p q)
    (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  subst hg₂
  rw [List.append_nil] at hcan ⊢
  exact hcap_of_period_span hTi g₁ hcan hfix₁ hspan t

/-- **L2 assemblée pour la classe dégénérée.** Miroir des deux corollaires
    d'assemblage précédents : une MacroCell dont la grille rendue à l'origine
    se scinde en une partie porteuse `2 ^ i`-périodique à fenêtre
    intra-partie et une partie vide satisfait l'égalité Hashlife à tout
    horizon `2 ^ k` sous `centralCorrect`. Après les unions basses
    (`_of_union_periodic`, T ∈ {1, 2, 4}) et les unions dyadiques séparées
    des deux côtés (`_of_union_periodic_dyadic`), la classe dégénérée
    exclue par `hne₁`/`hne₂` du maillon 3 est couverte : elle n'était qu'un
    oscillateur solitaire étalé sur sa période. -/
theorem hashlife_correct_margin_of_union_periodic_singleton (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T i : Nat} (hTi : T = 2 ^ i)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hfix₁ : evolve T g₁ = g₁)
    (hcan : Canonical (g₁ ++ g₂)) (hg₂ : g₂ = [])
    (hspan : ∀ s, ∃ p q, p ∈ evolve s g₁ ∧ q ∈ evolve s g₁ ∧ 2 ^ i ≤ chebDist p q) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_singleton hTi g₁ g₂ hfix₁ hcan hg₂ hspan t

/-! ### Maillon 5 — vaisseaux en formation (union de deux vaisseaux synchrones)

Les maillons 1 à 4 couvraient les unions **périodiques** (points fixes de
`evolve T`). Un vaisseau n'est pas un point fixe : `evolve p g = shift v g`
le déplace, et `hcap_of_union_periodic` ne s'y applique pas. Mais deux
vaisseaux de **même période** `p` et de **même déplacement** `v` dont les
trajectoires restent 3-séparées forment eux-mêmes un vaisseau : l'union
réapparaît après `p` étapes, translatée de `v`. La capture par la voie
vaisseau (`hcap_of_spaceship`) s'applique alors à l'union entière — deux
gliders synchrones séparés par trois cellules sont couverts par la même
preuve que chacun isolément. -/

/-- **Périodicité dérivée de l'union de deux vaisseaux synchrones.** Deux
    vaisseaux de même période `p > 0` et même déplacement `v`, dont les
    trajectoires restent 3-séparées, forment une union qui est elle-même un
    vaisseau de période `p` et de déplacement `v` — au sens fort de l'égalité
    de listes exigée par `hcap_of_spaceship`, et **sans hypothèse de
    canonicalité** (contrairement à `evolve_period_union` : les deux côtés du
    pont `Canonical.ext` sont canoniques inconditionnellement —
    `canonical_evolve_of_pos` à gauche, `canonical_shift` à droite). Les
    membres par `mem_evolve_union_sep` puis les deux jambes vaisseau, la
    translation absorbée par `mem_shift` des trois côtés. -/
theorem evolve_ship_union {p : Nat} (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (v : Int × Int) (hship₁ : evolve p g₁ = shift v g₁)
    (hship₂ : evolve p g₂ = shift v g₂) :
    evolve p (g₁ ++ g₂) = shift v (g₁ ++ g₂) := by
  apply Canonical.ext (canonical_evolve_of_pos hp0 _) (canonical_shift v _)
  intro q
  rw [mem_evolve_union_sep g₁ g₂ hsep p q, hship₁, hship₂,
    mem_shift v g₁ q, mem_shift v g₂ q, mem_shift v (g₁ ++ g₂) q]
  exact List.mem_append.symm

/-- **hcap des formations de vaisseaux — le maillon 5.** Pour deux vaisseaux
    synchrones (même `p > 0`, même `v`), aux trajectoires 3-séparées, dont
    chaque phase de l'union a un niveau de reconstruction divisible par `p`
    et dont la vitesse vérifie `2·|v.i| ≤ p`, tout instant `t` de la
    trajectoire de l'union est capturé : l'union est un vaisseau
    (`evolve_ship_union`), et la capture par la voie vaisseau
    (`hcap_of_spaceship`) s'y applique telle quelle. -/
theorem hcap_of_spaceship_formation {p : Nat} (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (v : Int × Int) (hship₁ : evolve p g₁ = shift v g₁)
    (hship₂ : evolve p g₂ = shift v g₂) (hcan : Canonical (g₁ ++ g₂))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (g₁ ++ g₂))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_spaceship (g₁ ++ g₂) hcan hp0 v
    (evolve_ship_union hp0 g₁ g₂ hsep v hship₁ hship₂) hdiv hspd1 hspd2

/-- **L3 clos pour les formations de vaisseaux synchrones.** Corollaire
    d'assemblage miroir de `hashlife_correct_margin_of_union_periodic` : une
    MacroCell dont la grille rendue à l'origine se scindle en deux vaisseaux
    de même période `p > 0` et même déplacement `v`, aux trajectoires
    3-séparées, satisfait l'égalité Hashlife à tout horizon `2^k` sous
    `centralCorrect`. Deuxième cas L3 **composé** après les unions
    périodiques : deux gliders synchrones séparés par trois cellules —
    chaque vaisseau couvert seul l'était déjà, leur formation ne l'était
    pas. -/
theorem hashlife_correct_margin_of_spaceship_formation (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hship₁ : evolve p g₁ = shift v g₁) (hship₂ : evolve p g₂ = shift v g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_spaceship_formation hp0 g₁ g₂ hsep v hship₁ hship₂ hcan (hsplit ▸ hdiv) hspd1 hspd2 t

/-! ### Maillon 6 — la clôture n-aire : familles finies d'oscillateurs séparés

Les maillons 2 à 5 closent L3 pour des unions de **deux** parties. La
généralisation n-aire suit le même schéma : une famille finie `L` de grilles
deux à deux distinctes (`L.Nodup` — un doublon ne peut pas être « séparé de
lui-même »), mutuellement 3-séparées à toute phase, de même période `T`, a une
union (`L.flatten`) T-périodique, capturée à tout horizon. La preuve de la
scission est une induction sur la liste dont le pas est exactement
`mem_evolve_union_sep` : la tête joue `g₁`, la queue jointe joue `g₂`, et la
séparation tête-queue s'hérite de la séparabilité uniforme de la famille.
C'est le dernier degré de liberté de la voie périodique : après lui, une
famille quelconque d'oscillateurs dyadiques bas séparés par trois cellules est
couverte en un seul énoncé. -/

/-- **L'évolution préserve le vide.** Lemme utilitaire du maillon 6 : l'union
    vide (`L = []`) évolue vers le vide à tout instant, par induction immédiate
    sur le temps (le pas de l'évolution du vide est le vide). -/
theorem evolve_nil (m : Nat) : evolve m ([] : Grid) = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [evolve_succ, ih]; rfl

/-- **Scission n-aire à tout temps sous séparation uniforme deux à deux.**
    Si chaque paire de membres **distincts** de la famille `L` reste 3-séparée
    **à chaque instant** de leurs trajectoires propres, alors l'évolution de
    l'union suit membre à membre l'union des évolutions, à tout instant :
    `q ∈ evolve s L.flatten ↔ ∃ g ∈ L, q ∈ evolve s g`. Induction sur `L` : le
    vide est préservé (`evolve_nil`), et le pas tête-queue est le maillon 2
    (`mem_evolve_union_sep`) — la séparation tête-queue se déduit de la
    séparabilité deux à deux via l'hypothèse d'induction sur la queue. -/
theorem mem_evolve_join_sep : ∀ (L : List Grid) (_ : L.Nodup),
    (∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r) →
    ∀ s q, q ∈ evolve s L.flatten ↔ ∃ g ∈ L, q ∈ evolve s g := by
  intro L
  induction L with
  | nil => intro _ _ s q; simp [evolve_nil]
  | cons g L' ih =>
    rintro hnd hsep s q
    obtain ⟨hg', hnd'⟩ := List.nodup_cons.mp hnd
    have hsep' : ∀ s g₁ h₁, g₁ ∈ L' → h₁ ∈ L' → g₁ ≠ h₁ →
        ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s h₁, 3 ≤ chebDist p r :=
      fun s g₁ h₁ hg₁ hh₁ hne =>
        hsep s g₁ h₁ (List.mem_cons_of_mem _ hg₁) (List.mem_cons_of_mem _ hh₁) hne
    have hsplit : ∀ s, ∀ p ∈ evolve s g, ∀ r ∈ evolve s L'.flatten, 3 ≤ chebDist p r := by
      intro s p hp r hr
      obtain ⟨h, hmem, hr'⟩ := (ih hnd' hsep' s r).mp hr
      exact hsep s g h (List.Mem.head _) (List.mem_cons_of_mem _ hmem)
        (fun heq => hg' (heq ▸ hmem)) p hp r hr'
    rw [show (g :: L').flatten = g ++ L'.flatten from rfl,
      mem_evolve_union_sep g L'.flatten hsplit s q, ih hnd' hsep' s q]
    constructor
    · rintro (hq | ⟨h, hmem, hq⟩)
      · exact ⟨g, List.Mem.head _, hq⟩
      · exact ⟨h, List.mem_cons_of_mem _ hmem, hq⟩
    · rintro ⟨h, hmem, hq⟩
      rcases List.mem_cons.1 hmem with rfl | hmem
      · exact Or.inl hq
      · exact Or.inr ⟨h, hmem, hq⟩

/-- **Périodicité de l'union n-aire.** Une famille finie de membres tous
    `T`-périodiques (`T > 0`), deux à deux distincts et mutuellement 3-séparés,
    forme une union `T`-périodique au sens fort de l'égalité de listes —
    même pont membres→égalité que `evolve_period_union` : les deux membres de
    l'égalité sont canoniques et ont les mêmes cellules par
    `mem_evolve_join_sep` et `List.mem_flatten`. -/
theorem evolve_period_join {T : Nat} (hT : 0 < T) (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten) :
    evolve T L.flatten = L.flatten := by
  apply Canonical.ext (canonical_evolve_of_pos hT _) hcan
  intro p
  rw [mem_evolve_join_sep L hnd hsep T p, List.mem_flatten]
  apply exists_congr
  intro g
  constructor
  · rintro ⟨hg, hp⟩; exact ⟨hg, by rw [← hfix g hg]; exact hp⟩
  · rintro ⟨hg, hp⟩; exact ⟨hg, by rw [hfix g hg]; exact hp⟩

/-- **hcap des familles périodiques — le maillon 6.** Pour une famille finie
    de membres de même période `T`, deux à deux distincts et mutuellement
    3-séparés, **tout** instant `t` voit sa reconstruction capturée, sous la
    condition de fenêtre `T ∣ 2^level` à l'instant `t` : l'union est
    `T`-périodique (`evolve_period_join`), chaque phase l'est aussi
    (`evolve_phase_fix`), reste canonique le long de la trajectoire, et la
    capture par la voie périodique s'applique. Généralisation 2→n exacte de
    `hcap_of_union_periodic`. -/
theorem hcap_of_union_periodic_family {T : Nat} (hT : 0 < T) (L : List Grid)
    (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten) (t : Nat)
    (hdiv : T ∣ 2 ^ (gridToMacroCellWithOffset (evolve t L.flatten)).2.level) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true := by
  have hperU : evolve T L.flatten = L.flatten := evolve_period_join hT L hnd hsep hfix hcan
  have hperm : evolve T (evolve t L.flatten) = evolve t L.flatten :=
    evolve_phase_fix _ hperU t
  have hgcan : Canonical (evolve t L.flatten) := by
    cases t with
    | zero => exact hcan
    | succ m => exact canonical_evolve_of_pos (by omega) _
  exact jumpCapturedF_reconstruction_of_period _ hgcan hT hperm hdiv

/-- **hcap des familles dyadiques basses — fenêtre gratuite.** Pour
    `T ∈ {1, 2, 4}` (natures mortes, oscillateurs de période 2 et 4), la
    condition de fenêtre `T ∣ 2^level` est entraînée par la seule
    non-vacuité de l'union, exactement comme dans le cas binaire
    `hcap_of_union_periodic_low` : la non-vacuité se propage le long de la
    trajectoire par périodicité (`evolve_ne_of_period_ne`), la borne n-aware
    donne `level ≥ 2`, et `1, 2, 4` divisent `2^level` dès `level ≥ 0, 1, 2`.
    C'est la forme consommable du maillon 6 : une famille quelconque
    d'oscillateurs de période 1, 2 ou 4, deux à deux 3-séparés, est capturée à
    tout horizon. -/
theorem hcap_of_union_periodic_family_low {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten)
    (hne : L.flatten ≠ []) (t : Nat) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true := by
  have hT : 0 < T := by rcases hT4 with rfl | rfl | rfl <;> omega
  have hperU : evolve T L.flatten = L.flatten :=
    evolve_period_join hT L hnd hsep hfix hcan
  have hne_t : evolve t L.flatten ≠ [] :=
    evolve_ne_of_period_ne hT L.flatten hperU hne t
  have hlvl2 : 2 ≤ (gridToMacroCellWithOffset (evolve t L.flatten)).2.level := by
    have hN := gridToMacroCellWithOffsetN_level_gt_n 2 (evolve t L.flatten) hne_t
    rw [gridToMacroCellWithOffsetN_le_two_eq 2 _ (by omega)] at hN
    cases hL : (gridToMacroCellWithOffset (evolve t L.flatten)).2.level with
    | zero => rw [hL] at hN; exact absurd hN (by decide)
    | succ m =>
      cases m with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m' => omega
  refine hcap_of_union_periodic_family hT L hnd hsep hfix hcan t ?_
  rcases hT4 with rfl | rfl | rfl
  · exact Nat.one_dvd _
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t L.flatten)).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t L.flatten)).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j * 2, by ring⟩
  · obtain ⟨j, hj⟩ : ∃ j, (gridToMacroCellWithOffset (evolve t L.flatten)).2.level
        = j + 2 := ⟨(gridToMacroCellWithOffset (evolve t L.flatten)).2.level - 2, by omega⟩
    rw [hj, pow_succ, pow_succ]
    exact ⟨2 ^ j, by ring⟩

/-- **L3 clos pour les familles d'oscillateurs dyadiques bas.** Corollaire
    d'assemblage miroir de `hashlife_correct_margin_of_union_periodic` : une
    MacroCell dont la grille rendue à l'origine est l'union d'une famille
    finie de parties de même période `T ∈ {1, 2, 4}`, deux à deux distinctes
    et mutuellement 3-séparées, satisfait l'égalité Hashlife à tout horizon
    `2^k` sous `centralCorrect`. Troisième et dernier degré de la voie
    périodique : n'importe combien de blinkers, toads et beacons séparés par
    trois cellules — chaque membre couvert seul l'était déjà, la famille
    entière ne l'était pas. -/
theorem hashlife_correct_margin_of_union_periodic_family (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT4 : T = 1 ∨ T = 2 ∨ T = 4)
    (L : List Grid) (hsplit : c.toGrid (0, 0) = L.flatten) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ p ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist p r)
    (hfix : ∀ g ∈ L, evolve T g = g) (hcan : Canonical L.flatten)
    (hne : L.flatten ≠ []) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_periodic_family_low hT4 L hnd hsep hfix hcan hne t

/-! ### Tranche 26 — flottes n-aires de vaisseaux synchrones (miroir du maillon 6)

Le maillon 5 closait L3 pour **deux** vaisseaux synchrones ; le maillon 6
généralisait la voie périodique à l'arité n. Le miroir côté vaisseau manque :
une flotte finie de vaisseaux de même période `p` et même déplacement `v`,
deux à deux distincts et mutuellement 3-séparés, n'est couverte par aucun
énoncé — chaque membre l'est (`hcap_of_spaceship`), la paire l'est
(`hcap_of_spaceship_formation`), la flotte de trois gliders ne l'est pas. La
scission n-aire suit le même schéma que `evolve_period_join` : l'égalité
membres→égalité passe par `mem_evolve_join_sep` (la séparation deux à deux
hérite de la tête à la queue), et la capture est celle de la voie vaisseau
appliquée à l'union, qui est elle-même un vaisseau. -/

/-- **Vaisseau de l'union n-aire.** Une famille finie de membres tous
    vaisseaux synchrones (`evolve p g = shift v g`, même `p > 0`, même `v`),
    deux à deux distincts et mutuellement 3-séparés à toute phase, forme une
    union elle-même vaisseau de même période et déplacement — même pont
    membres→égalité que `evolve_ship_union` : les deux membres de l'égalité
    sont canoniques et ont les mêmes cellules par `mem_evolve_join_sep`,
    `List.mem_flatten` et `mem_shift`. -/
theorem evolve_ship_join {p : Nat} (hp0 : 0 < p) (L : List Grid) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (v : Int × Int) (hship : ∀ g ∈ L, evolve p g = shift v g)
    (hcan : Canonical L.flatten) :
    evolve p L.flatten = shift v L.flatten := by
  apply Canonical.ext (canonical_evolve_of_pos hp0 _) (canonical_shift v _)
  intro q
  rw [mem_evolve_join_sep L hnd hsep p q, mem_shift v L.flatten q, List.mem_flatten]
  apply exists_congr
  intro g
  constructor
  · rintro ⟨hg, hq⟩
    exact ⟨hg, (mem_shift v g q).mp (by rw [← hship g hg]; exact hq)⟩
  · rintro ⟨hg, hq⟩
    exact ⟨hg, by rw [hship g hg]; exact (mem_shift v g q).mpr hq⟩

/-- **hcap des flottes de vaisseaux synchrones — le miroir vaisseau du
    maillon 6.** Pour une famille finie de vaisseaux de même période `p > 0`
    et même déplacement `v`, deux à deux distincts et mutuellement 3-séparés,
    dont chaque phase de l'union a un niveau de reconstruction divisible par
    `p` et dont la vitesse vérifie `2·|v.i| ≤ p`, tout instant `t` de la
    trajectoire de l'union est capturé : l'union est un vaisseau
    (`evolve_ship_join`), et la capture par la voie vaisseau
    (`hcap_of_spaceship`) s'y applique telle quelle. Généralisation 2→n
    exacte de `hcap_of_spaceship_formation`. -/
theorem hcap_of_spaceship_fleet {p : Nat} (hp0 : 0 < p) (L : List Grid)
    (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (v : Int × Int) (hship : ∀ g ∈ L, evolve p g = shift v g)
    (hcan : Canonical L.flatten)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i L.flatten)).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t L.flatten)).2 = true :=
  hcap_of_spaceship L.flatten hcan hp0 v
    (evolve_ship_join hp0 L hnd hsep v hship hcan) hdiv hspd1 hspd2

/-- **L3 clos pour les flottes de vaisseaux synchrones.** Corollaire
    d'assemblage miroir de `hashlife_correct_margin_of_union_periodic_family`
    : une MacroCell dont la grille rendue à l'origine est l'union d'une
    famille finie de vaisseaux de même période `p > 0` et même déplacement
    `v`, deux à deux distincts et mutuellement 3-séparés, satisfait l'égalité
    Hashlife à tout horizon `2^k` sous `centralCorrect`. Le degré n-aire de
    la voie vaisseau : n'importe combien de gliders synchrones séparés par
    trois cellules — chaque membre couvert seul l'était déjà, la flotte
    entière ne l'était pas. -/
theorem hashlife_correct_margin_of_spaceship_fleet (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {p : Nat} (hp0 : 0 < p) (v : Int × Int)
    (L : List Grid) (hsplit : c.toGrid (0, 0) = L.flatten) (hnd : L.Nodup)
    (hsep : ∀ s g h, g ∈ L → h ∈ L → g ≠ h →
      ∀ q ∈ evolve s g, ∀ r ∈ evolve s h, 3 ≤ chebDist q r)
    (hship : ∀ g ∈ L, evolve p g = shift v g) (hcan : Canonical L.flatten)
    (hdiv : ∀ i, i < p →
      p ∣ 2 ^ (gridToMacroCellWithOffset (evolve i (c.toGrid (0, 0)))).2.level)
    (hspd1 : -(p : Int) ≤ 2 * v.1 ∧ 2 * v.1 ≤ (p : Int))
    (hspd2 : -(p : Int) ≤ 2 * v.2 ∧ 2 * v.2 ≤ (p : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_spaceship_fleet hp0 L hnd hsep v hship hcan (hsplit ▸ hdiv)
    hspd1 hspd2 t
/-! ### Tranche 15 — unions de périodes mixtes (voie mod, containment)

Les maillons 2-4 de la chaîne des unions exigent que les deux parties partagent la
**même** période `T` (`evolve_period_union`). C'est une vraie restriction : la
juxtaposition naturelle — un clignotant (`T₁ = 2`) à côté d'un pulsar (`T₂ = 3`) —
ne la satisfait pas, et l'union n'est ni un oscillateur (période 6, non dyadique)
ni un vaisseau : **aucune** des chaînes single-pattern ne l'atteint. Cette tranche
l'ouvre par la voie mod (`hcap_of_period_mod`, containment des phases) : dès que
`T` est un multiple commun des deux périodes (`T₁ ∣ T`, `T₂ ∣ T` — le lcm sans le
calculer), l'union est `T`-périodique (`evolve_period_union_mul`), et la capture
suit à la condition de containment `hwin` sur les phases de l'union — le même prix
que la voie mod a toujours demandé (pulsar, tranche 8b), ici sur les `T` phases
de l'union au lieu des `T` phases d'un motif seul.

La brique géométrique `frame_contains_support` — le cadre de reconstruction
contient toujours le support de la grille reconstruite, à la marge et au
rounding dyadique près — est la **diagonale `i = 0`** de toute hypothèse `hwin`
(la phase de départ vit dans son propre cadre) : elle est gratuite pour tout
témoins, et c'est la graine des discharges partielles futures (containment
cross-phase par boîtes statiques des parties). -/

/-- **Le cadre de reconstruction contient le support.** Toute cellule vivante de
    `g` vit dans le carré `[o, o + 2^level)²` où `(o, level)` est le cadre de sa
    reconstruction `gridToMacroCellWithOffset g`. Preuve par le round-trip
    MEMBRES (sans hypothèse de canonicité, `mem_toGrid_gridToMacroCellWithOffset`)
    puis les bornes de domaine d'une cellule bien formée
    (`cellWfF_toGrid_bounds`, wf par `buildFromGrid_wf`). C'est la diagonale
    `i = 0` de toute hypothèse `hwin` de la voie mod : la phase de départ vit
    toujours dans son propre cadre. -/
theorem frame_contains_support (g : Grid) (p : Int × Int) (hp : p ∈ g) :
    (gridToMacroCellWithOffset g).1.1 ≤ p.1 ∧
      p.1 < (gridToMacroCellWithOffset g).1.1
        + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) ∧
      (gridToMacroCellWithOffset g).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + (2 ^ (gridToMacroCellWithOffset g).2.level : Int) := by
  have hwf : ((gridToMacroCellWithOffset g).2).wf = true := by
    unfold gridToMacroCellWithOffset
    exact buildFromGrid_wf g _ _ _
  exact cellWfF_toGrid_bounds (cellWf_of_wf _ hwf) _ _
    ((mem_toGrid_gridToMacroCellWithOffset g p).mpr hp)

/-- **Périodicité de l'union à périodes mixtes.** Si `T` est un multiple commun
    des périodes `T₁` (de `g₁`) et `T₂` (de `g₂`) et que les trajectoires restent
    3-séparées, l'union est `T`-périodique. Chaque partie retrouve son point fixe
    au multiple `mᵢ · Tᵢ = T` (`evolve_mulF_of_period`), et la scission
    `evolve_period_union` referme l'union. Interface en divisibilité (`T₁ ∣ T`,
    `T₂ ∣ T`) : le lecteur choisit le lcm ou tout multiple — la période commune
    exigée par les maillons 2-4 n'est plus une contrainte. -/
theorem evolve_period_union_mul {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) :
    evolve T (g₁ ++ g₂) = g₁ ++ g₂ := by
  obtain ⟨m₁, hm₁⟩ := hdv₁
  obtain ⟨m₂, hm₂⟩ := hdv₂
  exact evolve_period_union hT g₁ g₂ hsep
    (by rw [hm₁, Nat.mul_comm T₁ m₁]; exact evolve_mulF_of_period g₁ hfix₁ m₁)
    (by rw [hm₂, Nat.mul_comm T₂ m₂]; exact evolve_mulF_of_period g₂ hfix₂ m₂) hcan

/-- **hcap des unions de périodes mixtes.** Une union de deux oscillateurs de
    périodes `T₁`, `T₂` **divisant une période commune `T`** (c'est `T` qui est
    le multiple commun), aux
    trajectoires 3-séparées, est capturée à tout instant : l'union est
    `T`-périodique (`evolve_period_union_mul`) et la voie mod s'applique —
    contre le containment `hwin` des phases de l'union dans le cadre de la
    phase porteuse, le prix constant de cette voie depuis la tranche 8b.
    Première classe **composée hétérogène** : clignotant + pulsar (2, 3)
    n'était atteinte par aucune chaîne existante. -/
theorem hcap_of_union_mixed {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_period_mod (g₁ ++ g₂) hcan hT
    (evolve_period_union_mul hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan) hwin

/-- **L2 assemblée pour les unions de périodes mixtes.** Miroir des trois
    corollaires d'assemblage des unions (basses, dyadiques hautes, dégénérée) :
    une MacroCell dont la grille rendue à l'origine se scinde en deux
    oscillateurs de périodes `T₁`, `T₂` divisant une période commune `T`
    (distinctes dans le cas d'usage), séparés de
    trois cellules à toute phase et dont les phases de l'union vérifient le
    containment `hwin`, satisfait l'égalité Hashlife à tout horizon `2^k` sous
    `centralCorrect`. La classe clignotant + pulsar — deux oscillateurs réels
    du bestiaire, périodes 2 et 3 — est désormais dans le fragment. -/
theorem hashlife_correct_margin_of_union_mixed (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂))
    (hwin : ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_mixed hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan hwin t

/-! ### Tranche 16 — décharge de `hwin` par boîte statique d'orbite

Le containment `hwin` de la voie mod (tranches 8b, 15) est un énoncé en `T × T`
paires de phases : « toute phase `r` a son cadre de reconstruction qui contient
le support de toute phase `r + i` ». Pour un motif réel, vérifier cela paire par
paire est fastidieux ; ce qui est vrai — et suffisant — est plus simple :
**l'orbite entière vit dans une boîte statique**, et **le cadre de chaque phase
contient cette boîte**. Deux conditions indépendantes du couple `(r, i)`, donc
vérifiées une fois chacune. La présente tranche fait la réduction : tout témoin
de la paire (boîte, cadres) décharge intégralement `hwin`.

Pour un oscillateur borné (pulsar, clignotant), l'orbite est un ensemble fini
de phases au support borné : la boîte existe toujours — le travail concret
restant est l'inclusion boîte-dans-cadre (le cadre est un arrondi dyadique
margé du support de SA phase, donc l'inclusion demande un peu de marge, pas
une coïncidence exacte). La brique géométrique `frame_contains_support`
(tranche 15) est la diagonale `i = 0` : cadre de `r` contient le support de
`r` — il ne reste que les `T - 1` autres phases à couvrir par la boîte. -/

/-- **`hwin` déchargé par une boîte statique.** Si le support de chacune des
    `T` phases d'un motif `T`-périodique vit dans une boîte fixe
    `[a₁, a₂) × [b₁, b₂)`, et si le cadre de reconstruction de chaque phase
    contient cette boîte, alors le containment `hwin` (toute phase dans le
    cadre de toute autre) tient. Preuve : `evolve i (evolve r g)` se replie
    sur `evolve ((i + r) % T) g` (`evolve_add` + `evolve_mod_period`), dont
    le support est dans la boîte ; la boîte est dans le cadre de `r` ; les
    bornes se composent par `omega`. -/
theorem hwin_of_orbit_box {T : Nat} (hT0 : 0 < T) (g : Grid)
    (hper : evolve T g = g) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ r, r < T → ∀ i, i < T → ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) := by
  intro r hr i hi p hp
  rw [← evolve_add, evolve_mod_period g hper (i + r)] at hp
  obtain ⟨q1, q2, q3, q4⟩ := hbox ((i + r) % T) (Nat.mod_lt _ hT0) _ hp
  obtain ⟨f1, f2, f3, f4⟩ := hframe r hr
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **hcap par boîte statique, motif seul.** Application directe : la capture
    de la voie mod pour un motif `T`-périodique se déduit d'une boîte d'orbite
    et de l'inclusion boîte-dans-cadre pour chaque phase — sans énoncer le
    containment paire-par-paire. -/
theorem hcap_of_period_mod_of_box (g : Grid) (hg : Canonical g) {T : Nat}
    (hT0 : 0 < T) (hper : evolve T g = g) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r g)).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r g)).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true :=
  hcap_of_period_mod g hg hT0 hper
    (hwin_of_orbit_box hT0 g hper a₁ a₂ b₁ b₂ hbox hframe)
/-- **L2 assemblee pour `period_mod_of_box` — corollaire de reduction (tranche
    25).** Meme decharge pour la classe de la tranche 15 : un oscillateur
    `T`-periodique dont l'orbite vit dans une boite que contient le cadre de
    chaque phase est couvert par `hcap_of_period_mod_of_box` ; l'egalite
    Hashlife a tout horizon `2 ^ k` suit sous `centralCorrect`, sans sorry. -/
theorem hashlife_correct_margin_of_period_mod_of_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T : Nat} (hT0 : 0 < T)
    (hper : evolve T (c.toGrid (0, 0)) = c.toGrid (0, 0)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (c.toGrid (0, 0)),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_period_mod_of_box _ (canonical_sortDedup _) hT0 hper
      a₁ a₂ b₁ b₂ hbox hframe t)


/-- **hcap des unions mixtes par boîte statique.** La même décharge pour la
    classe hétérogène de la tranche 15 : une union `T`-périodique de deux
    oscillateurs de périodes distinctes est capturée dès que l'orbite de
    l'union vit dans une boîte que contient le cadre de chaque phase de
    l'union. Le témoin concret clignotant + pulsar (2, 3) n'a plus qu'à
    exhiber la boîte commune et les inclusions de cadre. -/
theorem hcap_of_union_mixed_of_box {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (g₁ ++ g₂),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true := by
  have hperU : evolve T (g₁ ++ g₂) = g₁ ++ g₂ :=
    evolve_period_union_mul hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
  exact hcap_of_union_mixed hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
    (hwin_of_orbit_box hT (g₁ ++ g₂) hperU a₁ a₂ b₁ b₂ hbox hframe)
/-- **L2 assemblee pour `union_mixed_of_box` — corollaire de reduction (tranche
    25).** Une MacroCell dont la grille rendue a l'origine se scinde en deux
    oscillateurs de periodes distinctes `T₁ ∣ T`, `T₂ ∣ T`, 3-separes, dont
    l'union vit dans une boite contenue par le cadre de chaque phase, satisfait
    l'egalite Hashlife a tout horizon `2 ^ k` sous `centralCorrect` — le
    maillon `hcap_of_union_mixed_of_box` releve la classe heterogene de la
    tranche 15 en `hcap`, sans sorry. -/
theorem hashlife_correct_margin_of_union_mixed_of_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k) {T T₁ T₂ : Nat} (hT : 0 < T)
    (hdv₁ : T₁ ∣ T) (hdv₂ : T₂ ∣ T) (g₁ g₂ : Grid)
    (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hfix₁ : evolve T₁ g₁ = g₁) (hfix₂ : evolve T₂ g₂ = g₂)
    (hcan : Canonical (g₁ ++ g₂)) (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ j, j < T → ∀ p ∈ evolve j (g₁ ++ g₂),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r, r < T →
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1 ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2 ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_mixed_of_box hT hdv₁ hdv₂ g₁ g₂ hsep hfix₁ hfix₂ hcan
    a₁ a₂ b₁ b₂ hbox hframe t


/-! ### Tranche 24 — capture par boîte statique du demi-cadre médian (apériodique)

La scoping tranche 3 (c.5551593604) avait identifié les classes hcap-atteignables
comme périodiques (`T ∣ 2^k`), puis 8a/8b les avait relâchées par containment des
phases ; la tranche 17 a fermé la route du corridor dilaté (il ne capture que du
vide). Cette tranche ouvre la classe **apériodique confinée** : aucune hypothèse
de périodicité ni de divisibilité — seule une **boîte statique** que la
trajectoire entière ne quitte jamais, placée dans le demi-cadre médian
`[2^(lvl-1), 3·2^(lvl-1))²` du cadrage origine. L'arithmétique y est exactement
celle du test `jumpCapturedF` (lecture shiftée de `3·2^(lvl-1)`, cf
`padCenter2_toGrid_shift`) : la boîte `[u, 3u)²` avec `u = 2^(lvl-1)` remonte
après shift dans `[4u, 6u)² = [2^lvl, 3·2^lvl)²` — la fenêtre exacte du
prédicat, sans sur-approximation de dérive. C'est la contrepartie « position
exacte » du corridor : là où la tranche 17 bornait la dérive par ±2^lvl (ce qui
forçait une boîte de largeur nulle), ici la boîte constate les positions réelles
de la trajectoire. La classe couvre sans les supposer les classes existantes
(natures mortes, oscillateurs, unions) et les trajectoires confinées sans point
fixe ni période — transitoires finis, motifs qui se stabilisent tard.

Chaîne miroir de 8a/8b : cellule → reconstruction → hcap → énoncé-cadre. -/

/-- **Tranche 24, maillon 1 — la boîte statique du demi-cadre médian capture le
    saut.** Si la trajectoire de la grille d'origine de `c` vit entière dans la
    boîte `[2^(lvl-1), 3·2^(lvl-1))²` (coordonnées du cadrage `(0, 0)`), le saut
    est capturé — sans hypothèse de périodicité. Le transport padded → origine
    (`padCenter2_toGrid_shift` + `evolve_shift`) ramène le test de fenêtre à une
    inclusion linéaire : la boîte lue à travers le shift `3·2^(lvl-1)` atterrit
    dans `[2^lvl, 3·2^lvl)²`, la fenêtre exacte de `jumpCapturedF`. Aucune
    hypothèse de wf : la boîte remplace la borne de contenu du cadre. -/
theorem jumpCapturedF_of_static_frame (c : MacroCell)
    (hlvl : 1 ≤ c.level)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s (c.toGrid (0, 0)),
      (2 ^ (c.level - 1) : Int) ≤ p.1 ∧ p.1 < 3 * (2 ^ (c.level - 1) : Int) ∧
      (2 ^ (c.level - 1) : Int) ≤ p.2 ∧ p.2 < 3 * (2 ^ (c.level - 1) : Int)) :
    jumpCapturedF c = true := by
  rw [jumpCapturedF_iff]
  intro p hp
  rw [padCenter2_toGrid_shift c hlvl, ← evolve_shift, mem_shift] at hp
  obtain ⟨b1, b2, b3, b4⟩ := hbox (2 ^ c.level) _ hp
  dsimp only at b1 b2 b3 b4
  -- Bornes du test : `2^lvl ≤ p.i < 2^lvl + 2^(lvl+1)` ; contenu shifté par
  -- `3·2^(lvl-1)` dans `[2^(lvl-1), 3·2^(lvl-1))` — linéaire en l'atome.
  have hpow : (2 ^ c.level : Int) = 2 * (2 ^ (c.level - 1) : Int) := by
    have hsplit : c.level = (c.level - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_succ]
    ring
  have hnext : ((2 ^ (c.level + 1) : Nat) : Int)
      = (2 ^ c.level : Int) + (2 ^ c.level : Int) := by
    rw [Nat.cast_pow, pow_succ]
    ring
  omega

/-- **Tranche 24, maillon 2 — capture de la reconstruction par boîte statique.**
    Variante grille du maillon 1 : la boîte est énoncée en coordonnées absolues,
    relativement au cadre de reconstruction de `g` (offset + demi-cadre médian).
    Le transport au cadrage origine (`toGrid_shift_grid` +
    `toGrid_gridToMacroCellWithOffset_eq`) calque la chaîne 8b. -/
theorem jumpCapturedF_reconstruction_of_static_frame (g : Grid) (hg : Canonical g)
    (hbox : ∀ i : Nat, ∀ p ∈ evolve i g,
      (gridToMacroCellWithOffset g).1.1
          + (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset g).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset g).1.2
          + (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset g).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset g).2 = true := by
  by_cases hne : g = []
  · subst hne
    decide
  · have hlvl : 1 ≤ (gridToMacroCellWithOffset g).2.level := by
      have hN := gridToMacroCellWithOffsetN_level_gt_n 2 g hne
      rw [gridToMacroCellWithOffsetN_le_two_eq 2 g (by omega)] at hN
      cases hL : (gridToMacroCellWithOffset g).2.level with
      | zero => rw [hL] at hN; exact absurd hN (by decide)
      | succ m => omega
    have hshift : (gridToMacroCellWithOffset g).2.toGrid (0, 0)
        = shift (0 - (gridToMacroCellWithOffset g).1.1,
            0 - (gridToMacroCellWithOffset g).1.2)
            ((gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1) :=
      toGrid_shift_grid _ 0 0 _ _
    have hrt : (gridToMacroCellWithOffset g).2.toGrid (gridToMacroCellWithOffset g).1
        = g := toGrid_gridToMacroCellWithOffset_eq g hg
    have hwin' : ∀ i : Nat, ∀ p ∈
        evolve i ((gridToMacroCellWithOffset g).2.toGrid (0, 0)),
      (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ∧
      (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < 3 * (2 ^ ((gridToMacroCellWithOffset g).2.level - 1) : Int) := by
      intro i p hp
      rw [hshift, ← evolve_shift, mem_shift, hrt] at hp
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hbox i _ hp
      dsimp only at hb1 hb2 hb3 hb4
      omega
    exact jumpCapturedF_of_static_frame _ hlvl hwin'

/-- **Tranche 24, maillon 3 — hcap de la classe apériodique confinée.** Chaque
    état `g_t` de la trajectoire porte sa boîte propre (le demi-cadre médian de
    SA reconstruction) : la prémisse `hwin` indexe par l'état de départ `r` et le
    temps écoulé `i`, sans borne temporelle — il n'y a plus de phase à réduire,
    la boîte se vérifie état par état. -/
theorem hcap_of_static_frame (g : Grid) (hg : Canonical g)
    (hwin : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int)) :
    ∀ t, jumpCapturedF (gridToMacroCellWithOffset (evolve t g)).2 = true := by
  intro t
  have hcan : Canonical (evolve t g) := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]
      simpa using hg
    · exact canonical_evolve_of_pos hpos _
  exact jumpCapturedF_reconstruction_of_static_frame _ hcan (hwin t)

/-- **Tranche 24 — L3 clos pour la classe apériodique confinée : correction
    Hashlife des trajectoires à boîte statique.** Sous containment médian des
    états (aucune périodicité, aucune divisibilité), l'égalité globale s'applique
    à tout horizon `2^k` sous `centralCorrect` — miroir de
    `hashlife_correct_margin_of_period_mod` sans son hypothèse de période. -/
theorem hashlife_correct_margin_of_static_frame (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hwin : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (c.toGrid (0, 0))),
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int)) :
    evolveHashlifeFast (2^k) (c.toGrid (0, 0)) = evolve (2^k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_hcap c k h_central
    (fun t _ => hcap_of_static_frame _ (canonical_sortDedup _) hwin t)

/-! ## Tranche 25 — L3 clos pour l'union de deux trajectoires apériodiques confinées

Premier cas **composé apériodique** de la chaîne de #13483. L'union `g₁ ++ g₂` de deux
parties dont les trajectoires restent **3-séparées** (`hsep`) est une grille unique :
sa capture à tout instant est celle de la classe apériodique confinée
(`hcap_of_static_frame`) appliquée à cette grille. La 3-séparation est la propriété
définissante de la classe — c'est elle qui, au maillon suivant, autorisera à dériver le
confinement de l'union du confinement des deux parties. Miroir apériodique de
`hcap_of_union_periodic` (le maillon 2), sans l'hypothèse de période : la capture ne
passe plus par la périodicité de l'union mais par le confinement statique de sa grille. -/

/-- **hcap de l'union de deux trajectoires apériodiques confinées — le maillon 8.**
    L'union `g₁ ++ g₂` est une grille ; `hcap_of_union_static` est la capture
    `hcap_of_static_frame` de cette grille, portée par la structure de la classe
    (3-séparation `hsep` + canonicalité de l'union `hcan`). -/
theorem hcap_of_union_static (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hcan : Canonical (g₁ ++ g₂)) (t : Nat)
    (hwinU : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int)) :
    jumpCapturedF (gridToMacroCellWithOffset (evolve t (g₁ ++ g₂))).2 = true :=
  hcap_of_static_frame (g₁ ++ g₂) hcan hwinU t

/-- **L3 clos pour l'union de deux trajectoires apériodiques confinées : correction
    Hashlife des unions apériodiques 3-séparées.** Corollaire d'assemblage miroir de
    `hashlife_correct_margin_of_static_frame` : une MacroCell dont la grille rendue à
    l'origine se scinde en deux parties 3-séparées, confinées dans un cadre statique,
    est corrigée par `evolveHashlifeFast` sur tout horizon `2^k` sous `centralCorrect`.
    Premier cas L3 **composé apériodique** de la chaîne (l'analogue apériodique de
    `hashlife_correct_margin_of_union_periodic`, le maillon 2). -/
theorem hashlife_correct_margin_of_union_static (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (g₁ g₂ : Grid) (hsplit : c.toGrid (0, 0) = g₁ ++ g₂)
    (hsep : ∀ s, ∀ p ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist p r)
    (hcan : Canonical (g₁ ++ g₂))
    (hwinU : ∀ r i : Nat, ∀ p ∈ evolve i (evolve r (g₁ ++ g₂)),
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (g₁ ++ g₂))).2.level - 1) : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) := by
  refine hashlife_correct_margin_of_hcap c k h_central ?_
  intro t _
  rw [hsplit]
  exact hcap_of_union_static g₁ g₂ hsep hcan t hwinU

/-! ## Tranche 27 — décharge par boîte statique du cadre apériodique

Cette tranche décharge le `hwin` de la classe apériodique confinée par la voie
idiomatique du dépôt — le miroir apériodique de `hwin_of_orbit_box`, la décharge
par boîte de la voie mod : il suffit d'exhiber une **boîte statique**
`[a₁, a₂) × [b₁, b₂)` qui contient toute la trajectoire de `g` (`hbox`) et que le
cadre de reconstruction de chaque état `evolve r g` contient dans son demi-cadre
médian (`hframe`) — le prédicat `hwin` n'est plus un axiome, c'est une conséquence
du témoin de boîte (`hwin_of_static_box`). L'apériodicité supprime le repli
périodique (`evolve_add` seul, sans `evolve_mod_period`) ; la cible est le
**demi-cadre médian** `[o + 2^(lvl-1), o + 3·2^(lvl-1))` de la classe apériodique,
pas le cadre complet. Le corollaire `hashlife_correct_margin_of_static_box`,
branché sur ce lemme, clôt la correction Hashlife de n'importe quelle grille
apériodique confinée dans une boîte statique. Les unions de trajectoires
apériodiques 3-séparées (maillons 8 et 9) attendent le maillon 11, qui dérivera le
cadre de l'union des cadres des parties grâce à la 3-séparation. -/

theorem hwin_of_static_box (g : Grid) (hg : Canonical g)
    (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s g,
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r : Nat,
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int)) :
    ∀ r i : Nat, ∀ p ∈ evolve i (evolve r g),
      (gridToMacroCellWithOffset (evolve r g)).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.1 ∧
        p.1 < (gridToMacroCellWithOffset (evolve r g)).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r g)).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) ≤ p.2 ∧
        p.2 < (gridToMacroCellWithOffset (evolve r g)).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r g)).2.level - 1) : Int) := by
  intro r i p hp
  rw [← evolve_add] at hp
  obtain ⟨q1, q2, q3, q4⟩ := hbox (i + r) p hp
  obtain ⟨f1, f2, f3, f4⟩ := hframe r
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **L3 clos par boîte statique — correction Hashlife d'une grille apériodique
    confinée (corollaire de `hwin_of_static_box`).** Le `hwin` de la classe
    apériodique confinée n'est plus un axiome : il est déchargé par une boîte
    statique `hbox` contenant la trajectoire de la grille rendue à l'origine et
    contenue dans le demi-cadre médian du cadre de chaque état (`hframe`), via
    `hwin_of_static_box`. Corollaire d'assemblage de
    `hashlife_correct_margin_of_static_frame` (maillon 3) par le lemme de la
    tranche. -/
theorem hashlife_correct_margin_of_static_box (c : MacroCell) (k : Nat)
    (h_central : centralCorrect c k)
    (hcan : Canonical (c.toGrid (0, 0)))
    (a₁ a₂ b₁ b₂ : Int)
    (hbox : ∀ s : Nat, ∀ p ∈ evolve s (c.toGrid (0, 0)),
      a₁ ≤ p.1 ∧ p.1 < a₂ ∧ b₁ ≤ p.2 ∧ p.2 < b₂)
    (hframe : ∀ r : Nat,
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ a₁ ∧
        a₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.1
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ∧
      (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int) ≤ b₁ ∧
        b₂ ≤ (gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).1.2
          + 3 * (2 ^ ((gridToMacroCellWithOffset (evolve r (c.toGrid (0, 0)))).2.level - 1) : Int)) :
    evolveHashlifeFast (2 ^ k) (c.toGrid (0, 0)) = evolve (2 ^ k) (c.toGrid (0, 0)) :=
  hashlife_correct_margin_of_static_frame c k h_central
    (hwin_of_static_box (c.toGrid (0, 0)) hcan a₁ a₂ b₁ b₂ hbox hframe)

/-! ### Tranche 23 — restitution publique du mur SW (`wall_sw_agreement`)

Dernier des quatre murs restitue, en miroir du mur NE (permutation des coordonnees).
Le mur SW prive (`p4_sw_overlap_wall`, Walls/SW.lean:106-254) couvre le supercell
`node R4 R5 R7 R8` ; la tranche le recopie en enonce public bati sur les seules
briques publiques de `Foundation`, sans deprivatisation ni impact i18n.

Son quadrant SO repose sur `p4_sw_parent_agree_n7`, prive et **sans analogue
public** : la tranche restitue donc d'abord `sw_parent_agree_n7` (copie publique,
nom change, preuve inchangee) — quatrieme et derniere brique de quadrant a sortir
de `Walls/`. Les trois autres sont publiques : `p4_nw_parent_agree_n4`
(Foundation.lean:3317), le centre `p4_nw_parent_agree_n5` **partage** avec les murs
NW/NE, et `p4_sw_parent_agree_n8` (Foundation.lean:3567).

Comme les murs NW et NE (et le mur SE pour ses trois premiers `hcc`), l'enonce est
**renforce** par rapport au mur prive : les quatre `hcc{4,5,7,8}` ne sont pas des
parametres mais des derivations en tete de preuve (`centralCorrect_free_of_wf`,
tranche 18) — le mur n'exige que la geometrie, du statement.
-/

/-- **Accord parent / `n7` translate de `(2·2^K, 0)` sur `[2·2^K, 4·2^K) x [0, 2·2^K)`**,
    ou `K` est le niveau du parent (`2^K = 2^k` dans l'enonce). Restitution publique du
    lemme prive `p4_sw_parent_agree_n7` (Walls/SW.lean:19-50) : enonce et preuve
    inchanges, seule la visibilite change. `n7` est l'enfant SW du parent lui-meme
    (comme `n3` est son enfant NE) : une seule decomposition suffit, les trois autres
    quadrants du parent s'excluent par leurs bornes. -/
theorem sw_parent_agree_n7 (k : Nat)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
      sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (x : Int × Int)
    (hx : (2 ^ k : Int) + (2 ^ k : Int) ≤ x.1 ∧
          x.1 < (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) + (2 ^ k : Int) ∧
          0 ≤ x.2 ∧ x.2 < (2 ^ k : Int) + (2 ^ k : Int)) :
    isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
        (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) x
      = isAlive ((node sw_nw sw_ne sw_sw sw_se).toGrid
          ((2 ^ k : Int) + (2 ^ k : Int), 0)) x := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  apply p4_bool_eq_of_iff
  rw [isAlive_true_iff_mem_local, isAlive_true_iff_mem_local]
  have hBB : (2 ^ (k + 1) : Int) = (2 ^ k : Int) + (2 ^ k : Int) := by
    rw [pow_succ]; ring
  rw [mem_toGrid_node (nw := node nw_nw nw_ne nw_sw nw_se), hn1_l, hBB]
  simp only [Int.zero_add, Int.add_zero]
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨hr, -⟩ := p4_mem_toGrid_lt _ _ _ x hn1_w h
      rw [hn1_l, hBB] at hr
      exfalso; omega
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_origin_le _ _ _ x h
      exfalso; omega
    · exact h
    · obtain ⟨-, hc⟩ := p4_mem_toGrid_origin_le _ _ _ x h
      exfalso; omega
  · intro h
    exact Or.inr (Or.inr (Or.inl h))


set_option maxHeartbeats 4000000 in
/-- **Mur SW (restitution publique de `p4_sw_overlap_wall`).** Sur la boite
    Chebyshev `2^(k-1)` autour d'un point `p` de la fenetre SW, la grille parent
    une-fois half-steppee coincide avec le supercell seconde vague `node R4 R5 R7 R8`
    lu au point local `(q.1 - (2^k + 2^(k-1)), q.2 - 2^(k-1))`.

    Quatrieme et dernier mur : meme assemblage que les murs NW/NE, coordonnees
    permutees — fenetre -> quadrant (`by_cases` sur le point recentre) -> localite
    Chebyshev (`evolve_box_agree_local`) sur le noeud de recombinaison du quadrant
    (`p4_nw_parent_agree_n4/n5`, `sw_parent_agree_n7`, `p4_sw_parent_agree_n8`) ->
    caracterisation `p4_nw_rside_char_*` (parametrique, reutilisee telle quelle sur
    le quadruple `(R4, R5, R7, R8)`). Les 14 hypotheses structurelles
    `hn{1,2,3,4,5,7,8}_l/_w` sont conservees intactes (porteuses, comme dans le mur
    prive) ; les `hcc{4,5,7,8}` sont gratuites par la tranche 18. -/
theorem wall_sw_agreement
    (k : Nat) (hk1 : 1 ≤ k)
    (nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
     sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se : MacroCell)
    (R4 R5 R7 R8 : MacroCell)
    (hR4 : R4 = hashlifeResultAux (k + 1) (node nw_sw nw_se sw_nw sw_ne))
    (hR5 : R5 = hashlifeResultAux (k + 1) (node nw_se ne_sw sw_ne se_nw))
    (hR7 : R7 = hashlifeResultAux (k + 1) (node sw_nw sw_ne sw_sw sw_se))
    (hR8 : R8 = hashlifeResultAux (k + 1) (node sw_ne se_nw sw_se se_sw))
    (hn1_l : (node nw_nw nw_ne nw_sw nw_se).level = k + 1)
    (hn2_l : (node nw_ne ne_nw nw_se ne_sw).level = k + 1)
    (hn3_l : (node ne_nw ne_ne ne_sw ne_se).level = k + 1)
    (hn4_l : (node nw_sw nw_se sw_nw sw_ne).level = k + 1)
    (hn5_l : (node nw_se ne_sw sw_ne se_nw).level = k + 1)
    (hn7_l : (node sw_nw sw_ne sw_sw sw_se).level = k + 1)
    (hn8_l : (node sw_ne se_nw sw_se se_sw).level = k + 1)
    (hn1_w : (node nw_nw nw_ne nw_sw nw_se).wf = true)
    (hn2_w : (node nw_ne ne_nw nw_se ne_sw).wf = true)
    (hn3_w : (node ne_nw ne_ne ne_sw ne_se).wf = true)
    (hn4_w : (node nw_sw nw_se sw_nw sw_ne).wf = true)
    (hn5_w : (node nw_se ne_sw sw_ne se_nw).wf = true)
    (hn7_w : (node sw_nw sw_ne sw_sw sw_se).wf = true)
    (hn8_w : (node sw_ne se_nw sw_se se_sw).wf = true)
    (hR4_l : R4.level = k) (hR5_l : R5.level = k)
    (hR7_l : R7.level = k) (hR8_l : R8.level = k)
    (p : Int × Int)
    (hp : ((2^k + (2^k : Int))) ≤ p.1 ∧
          p.1 < ((2^k + (2^k : Int))) + 2^((k - 1) + 1) ∧
          (2^k : Int) ≤ p.2 ∧ p.2 < (2^k : Int) + 2^((k - 1) + 1)) :
    ∀ q, chebDist p q ≤ 2^(k - 1) →
      isAlive (evolve (2^(k - 1))
          ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
                 (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid
            (0, 0))) q
        = isAlive ((node R4 R5 R7 R8).toGrid (0, 0))
            (q.1 - ((2^k : Int) + (2^(k - 1) : Int)), q.2 - (2^(k - 1) : Int)) := by
  have hcc4 : centralCorrect (node nw_sw nw_se sw_nw sw_ne) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn4_w (by rw [hn4_l]; omega)
  have hcc5 : centralCorrect (node nw_se ne_sw sw_ne se_nw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn5_w (by rw [hn5_l]; omega)
  have hcc7 : centralCorrect (node sw_nw sw_ne sw_sw sw_se) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn7_w (by rw [hn7_l]; omega)
  have hcc8 : centralCorrect (node sw_ne se_nw sw_se se_sw) (k - 1) :=
    centralCorrect_free_of_wf _ (k - 1) hn8_w (by rw [hn8_l]; omega)
  intro q hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  have hA : (2 ^ (k - 1 + 1) : Int) = (2 ^ k : Int) := by
    have hk : k - 1 + 1 = k := by omega
    rw [hk]
  have hu2 : (2 ^ k : Int) = (2 ^ (k - 1) : Int) + (2 ^ (k - 1) : Int) := by
    rw [← hA, pow_succ]; ring
  have hcastu : ((2 ^ (k - 1) : Nat) : Int) = (2 ^ (k - 1) : Int) := by norm_cast
  rw [hA] at hp2 hp4
  obtain ⟨hq1, hq2⟩ := coord_bound_of_chebDist_le p q _ hq
  by_cases hcx1 : q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) <;>
    by_cases hcx2 : q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int)
  · -- Quadrant NO du supercell : `n4`, translaté `(2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (0 : Int))
              ((node nw_sw nw_se sw_nw sw_ne).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n4 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn4_l hn4_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_nw k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant NE du supercell : `n5` (nœud centre, PARTAGÉ avec les murs NW/NE),
    -- translaté `(2^k, 2^k)`. Réutilisation directe de `p4_nw_parent_agree_n5`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int), (2 ^ k : Int))
              ((node nw_se ne_sw sw_ne se_nw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_nw_parent_agree_n5 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn2_l hn2_w
        hn4_l hn4_w hn5_l hn5_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : 0 ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_ne k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SO du supercell : `n7` (l'enfant SW du parent), translaté `(2·2^k, 0)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (0 : Int))
              ((node sw_nw sw_ne sw_sw sw_se).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact sw_parent_agree_n7 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        0 ≤ q.2 - (2 ^ (k - 1) : Int) ∧ q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_sw k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega
  · -- Quadrant SE du supercell : `n8`, translaté `(2·2^k, 2^k)`.
    have hbox : ∀ r, chebDist q r ≤ 2 ^ (k - 1) →
        isAlive ((node (node nw_nw nw_ne nw_sw nw_se) (node ne_nw ne_ne ne_sw ne_se)
            (node sw_nw sw_ne sw_sw sw_se) (node se_nw se_ne se_sw se_se)).toGrid (0, 0)) r
          = isAlive (shift ((2 ^ k : Int) + (2 ^ k : Int), (2 ^ k : Int))
              ((node sw_ne se_nw sw_se se_sw).toGrid (0, 0))) r := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := coord_bound_of_chebDist_le q r _ hr
      rw [isAlive_shift, ← p4_isAlive_toGrid_shift]
      exact p4_sw_parent_agree_n8 k nw_nw nw_ne nw_sw nw_se ne_nw ne_ne ne_sw ne_se
        sw_nw sw_ne sw_sw sw_se se_nw se_ne se_sw se_se hn1_l hn1_w hn3_l hn3_w
        hn7_l hn7_w hn8_l hn8_w r
        ⟨by omega, by omega, by omega, by omega⟩
    have hL := evolve_box_agree_local (2 ^ (k - 1)) _ _ q hbox
    rw [hL, ← evolve_shift, isAlive_shift]
    have hx' : (2 ^ k : Int) ≤ q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) ∧
        q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)) < (2 ^ k : Int) + (2 ^ k : Int) ∧
        (2 ^ k : Int) ≤ q.2 - (2 ^ (k - 1) : Int) ∧
        q.2 - (2 ^ (k - 1) : Int) < (2 ^ k : Int) + (2 ^ k : Int) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [p4_nw_rside_char_se k hk1 _ _ _ _ R4 R5 R7 R8 hR4 hR5 hR7 hR8 hR4_l
        hcc4 hcc5 hcc7 hcc8
        (q.1 - ((2 ^ k : Int) + (2 ^ (k - 1) : Int)), q.2 - (2 ^ (k - 1) : Int)) hx']
    congr 1
    ext <;> (try dsimp only) <;> omega

/-! ## Tranche 28 — formation cœur–vaisseau : cœur périodique et vaisseau de périodes quelconques

Le maillon 5 (`evolve_ship_union`, `hcap_of_spaceship_formation`) couvre l'union
de deux vaisseaux **synchrones** — même période `p`, même déplacement `v` : leur
union est elle-même un vaisseau, et la capture par la voie vaisseau
(`hcap_of_spaceship`) s'applique alors à l'union entière. La tranche 26
(`evolve_ship_join`, `hcap_of_spaceship_fleet`) étend cette clôture aux flottes
synchrones n-aires. La classe laissée ouverte est la formation
**cœur–vaisseau** : un cœur périodique (`evolve T g₁ = g₁`) et un vaisseau
(`evolve p g₂ = shift v g₂`), de périodes a priori différentes.

Un tel assemblage n'est pas un vaisseau — le cœur ne se translate pas — donc
`evolve_ship_union` et `evolve_ship_join` ne s'y appliquent pas. Il réapparaît
cependant après `Nat.lcm T p` étapes : le cœur est revenu à lui-même et le
vaisseau s'est translaté du déplacement accumulé sur `Nat.lcm T p / p` cycles.
C'est la moitié **algébrique** de la composition. La **capture** (`hcap`,
`jumpCapturedF`) de cette classe reste le maillon suivant et n'est pas
revendiquée ici. -/

/-- **Déplacement accumulé du vaisseau d'une formation cœur–vaisseau.** Sur
    `Nat.lcm T p` étapes, un vaisseau de période `p` et de déplacement `v`
    effectue `Nat.lcm T p / p` cycles : son déplacement total vaut ce nombre de
    cycles fois `v`. -/
def coreShipDrift (T p : Nat) (v : Int × Int) : Int × Int :=
  (((Nat.lcm T p / p : Nat) : Int) * v.1, ((Nat.lcm T p / p : Nat) : Int) * v.2)

/-- **Itération d'un vaisseau.** Un motif `g` dont chaque cycle de `p` étapes
    translate de `v` s'est translaté de `m` fois `v` après `m` cycles. Induction
    sur `m` : `evolve_add` scinde `p + m·p`, `evolve_shift` fait commuter
    évolution et translation d'un cycle, `shift_shift` compose les translations.
    Le cas `m = 0` est `shift_zero`, qui exige la canonicité `hg` (`shift (0, 0)`
    n'est l'identité que sur une grille canonique). Le vecteur est décomposé en
    composantes dès l'entrée (`obtain`), pour donner à `shift_shift` — énoncée à
    composantes explicites — la forme `shift (a₁, a₂) (shift (b₁, b₂) g)` qu'elle
    réécrit. Aucune positivité de `p` n'est requise. -/
theorem evolve_mul_shift_ship {p : Nat} (g : Grid) (hg : Canonical g)
    (v : Int × Int) (hship : evolve p g = shift v g) (m : Nat) :
    evolve (m * p) g = shift (((m : Nat) : Int) * v.1, ((m : Nat) : Int) * v.2) g := by
  obtain ⟨v₁, v₂⟩ := v
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, evolve_zero]
    exact (shift_zero hg).symm
  | succ m ih =>
    have hsplit : p + m * p = (m + 1) * p := by ring
    rw [← hsplit, evolve_add, ih, ← evolve_shift, hship, shift_shift]
    congr 1
    ext <;> push_cast <;> ring

/-- **Loi de mouvement d'une formation cœur–vaisseau (forme ensembliste).** Un cœur
    `T`-périodique et un vaisseau `(p, v)`, aux trajectoires 3-séparées : après
    `Nat.lcm T p` étapes, l'état de l'union est, au sens de l'appartenance, le
    cœur inchangé plus le vaisseau translaté de `coreShipDrift T p v`. Aucune
    hypothèse de canonicité sur l'**assemblage**, ni de positivité de `T` ou de
    `p`, n'est requise : seule la canonicité du vaisseau (`hg₂`, héritée du cas
    `m = 0` de `evolve_mul_shift_ship`). Le cœur revient par
    `evolve_mulF_of_period` appliqué au quotient `Nat.lcm T p / T`, le vaisseau
    par `evolve_mul_shift_ship` appliqué au quotient `Nat.lcm T p / p`, et la
    preuve ne manipule que `mem_shift` et la loi d'union `mem_evolve_union_sep`. -/
theorem mem_evolve_lcm_core_ship {T p : Nat} (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hper : evolve T g₁ = g₁) (v : Int × Int) (hship : evolve p g₂ = shift v g₂)
    (hg₂ : Canonical g₂) (q : Int × Int) :
    q ∈ evolve (Nat.lcm T p) (g₁ ++ g₂)
      ↔ q ∈ g₁ ∨ (q.1 - (coreShipDrift T p v).1, q.2 - (coreShipDrift T p v).2) ∈ g₂ := by
  have hLT : T ∣ Nat.lcm T p := Nat.dvd_lcm_left T p
  have hLp : p ∣ Nat.lcm T p := Nat.dvd_lcm_right T p
  have hcore : evolve (Nat.lcm T p) g₁ = g₁ := by
    rw [← Nat.div_mul_cancel hLT]
    exact evolve_mulF_of_period g₁ hper (Nat.lcm T p / T)
  have hshipL : evolve (Nat.lcm T p) g₂ = shift (coreShipDrift T p v) g₂ := by
    rw [← Nat.div_mul_cancel hLp]
    simpa only [coreShipDrift] using
      evolve_mul_shift_ship g₂ hg₂ v hship (Nat.lcm T p / p)
  rw [mem_evolve_union_sep g₁ g₂ hsep (Nat.lcm T p) q, hcore, hshipL, mem_shift]

/-- **Loi de mouvement d'une formation cœur–vaisseau (forme listes).** Même
    contenu que `mem_evolve_lcm_core_ship`, élevé à l'égalité de grilles par
    `Canonical.ext` : le membre de gauche est canonique
    (`canonical_evolve_of_pos`, d'où `hT0` et `hp0` : `Nat.lcm T p > 0`), le
    membre de droite est supposé canonique (`hcan`). Chaque partie est
    canonique (`canonical_evolve_of_pos`, `canonical_shift`), mais leur
    concaténation ne l'est pas en général (ordre des deux parties) : la
    canonicité de l'assemblage reste une hypothèse, comme le `hcan` de
    `evolve_period_union`. -/
theorem evolve_lcm_core_ship {T p : Nat} (hT0 : 0 < T) (hp0 : 0 < p) (g₁ g₂ : Grid)
    (hsep : ∀ s, ∀ q ∈ evolve s g₁, ∀ r ∈ evolve s g₂, 3 ≤ chebDist q r)
    (hper : evolve T g₁ = g₁) (v : Int × Int) (hship : evolve p g₂ = shift v g₂)
    (hg₂ : Canonical g₂) (hcan : Canonical (g₁ ++ shift (coreShipDrift T p v) g₂)) :
    evolve (Nat.lcm T p) (g₁ ++ g₂) = g₁ ++ shift (coreShipDrift T p v) g₂ := by
  apply Canonical.ext (canonical_evolve_of_pos (Nat.lcm_pos hT0 hp0) _) hcan
  intro q
  rw [mem_evolve_lcm_core_ship g₁ g₂ hsep hper v hship hg₂ q]
  simp only [List.mem_append, mem_shift]

/-! ## Synthèse — le fragment est non vide et l'énoncé-cadre est honnête

`supportInMargin` est décidable et témoigné sur le bestiaire (ci-dessus). L'énoncé-cadre
`hashlife_correct_margin` porte la correction relative au fragment (en habillage — voir
note *inconditionnel-en-attente* dans sa docstring : le prédicat est tautologique, le
cœur de recherche reste l'assemblage borné P4/P5) ; son `sorry` documente ouvertement
l'assemblage borné P4/P5 encore ouvert (`p4_nw_overlap_wall`, ai-01 c.94).
Stratégie pour la suite de #6724 : les murs NE/SW/SE bornés sont FERMÉS et `p5_large_n_jumpN`
est prouvé (b3') — la réduction L2 ci-dessus est en place, restent les maillons L3 (le pont
`centralCorrect → hcap`, l'assemblage borné proprement dit) et L4 (égalité restreinte →
globale), qui déchargeront le `sorry` de `hashlife_correct_margin`. **Premier maillon L3
clos** (tranche 3, étape 4) : la classe `T = 1` des natures mortes est intégralement
relevée en `hcap` (`hcap_of_still_life` → `hashlife_correct_margin_of_still_life`),
sans sorry — la généralisation aux autres classes périodiques `T ∣ 2^k` suivra le même
schéma (round-trip canonique → point fixe transporté → capture).
-/

end Life
end Conway
