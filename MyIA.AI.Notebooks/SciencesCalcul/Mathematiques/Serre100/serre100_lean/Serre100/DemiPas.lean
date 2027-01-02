/-
# Le demi-pas : se retrouver au milieu sans l'avoir noté

Graine **M11** de la feuille « Mathématiques » (#30001), en pendant du carnet
`SERRE-04-lemme-yoneda-categories-finies-Python.ipynb` (série *Serre 100*,
EPIC #16334 — voie de graduation « pendants kernel »).

Le carnet 04 *calcule* le lemme de Yoneda sur des catégories finies : il
énumère les transformations naturelles et vérifie la bijection entrée par
entrée. Le présent module prouve un fait que le carnet ne peut pas
calculer, parce qu'il ne parle d'aucun ensemble fini.

**Deux gestes réversibles, un départ, une arrivée.** On connaît `x` (départ)
et `y` (arrivée). Deux gestes `A` et `B`, chacun son propre inverse. Une
*description* `S` dit ce qu'on voit de l'état courant. On pose alors les
deux questions :

- « que dirait `S` après `A`, depuis `x` ? » → `S (A x)` ;
- « que dirait `S` après `B`, depuis `y` ? » → `S (B y)`.

Si `A` a été fait en premier (`y = B (A x)`), les deux réponses coïncident :
`B y = A x`, parce que `B` est son propre inverse. Si c'est `B` qui a été
fait en premier (`y = A (B x)`), alors `B y = (BA)² (A x)` : le second geste
ne ramène pas à `A x`, il ramène **au milieu** — un demi-pas plus loin. Les
deux réponses ne sont alors égales que si `S` ne distingue pas `z` de
`(BA)² z`.

Les trois théorèmes sont énoncés **sans hypothèse de finité** : `X` est un
type quelconque, et les seules hypothèses mobilisées sont `hA` et `hB`
(chaque geste est son propre inverse) et, pour la détection, la
séparation `S z ≠ S ((BA)² z)`.

Le témoin fini, lui, est vérifié par le noyau : sur le cycle à huit états,
avec `A (x) = -x` et `B (x) = 2 - x`, il y a **16 descriptions sur 256** qui
détectent le demi-pas, et **aucune des 240 autres** ne marche partout.

Plan :

1. `IsInvolution` : un geste réversible.
2. Les trois théorèmes : coïncidence, demi-pas, détection.
3. Le témoin : le cycle à huit états, 256 descriptions, 16 bonnes.
-/

set_option autoImplicit false

-- Les deux dénombrements du témoin (256 descriptions, 16 bonnes) sont
-- réduits par le noyau : la profondeur de récursion par défaut est trop
-- faible pour le `List.filter` sur les 256 descriptions.
set_option maxRecDepth 400000

namespace Serre100

/-! ## 1. Un geste réversible -/

/-- Un geste `f` est réversible quand il est son propre inverse. -/
def IsInvolution {X : Type} (f : X → X) : Prop := ∀ x : X, f (f x) = x

/-! ## 2. Les deux questions -/

/-- La réponse à « que dirait `S` après `A`, depuis `x` ? ». -/
def repereA {X : Type} (S : X → Bool) (A : X → X) (x : X) : Bool := S (A x)

/-- La réponse à « que dirait `S` après `B`, depuis `y` ? ». -/
def repereB {X : Type} (S : X → Bool) (B : X → X) (y : X) : Bool := S (B y)

/-- Le milieu : l'état atteint par le second geste quand c'est `B` qui a été
fait en premier, soit `(BA)² (A x)`. -/
def milieu {X : Type} (A B : X → X) (x : X) : X := B (A (B (A x)))

/-! ## 3. Les trois théorèmes -/

/-- **A d'abord.** Si `A` a été fait en premier (`y = B (A x)`), les deux
réponses coïncident : `B y = A x`. Aucune hypothèse de finité. -/
theorem reponses_coincident {X : Type} (A B : X → X)
    (hB : ∀ y : X, B (B y) = y) (S : X → Bool) (x : X) :
    repereA S A x = repereB S B (B (A x)) := by
  simp [repereA, repereB, hB]

/-- **B d'abord.** Si `B` a été fait en premier (`y = A (B x)`), le second
geste ramène au milieu : `B y = (BA)² (A x)`. Aucune hypothèse de finité. -/
theorem demi_pas {X : Type} (A B : X → X)
    (hA : ∀ z : X, A (A z) = z) (x : X) :
    B (A (B x)) = B (A (B (A (A x)))) := by
  simp [hA]

/-- **Détection.** Si `S` distingue toujours `z` de `(BA)² z`, alors les
deux réponses diffèrent quand `B` a été fait en premier : le demi-pas est
visible. Aucune hypothèse de finité. -/
theorem demi_pas_detecte {X : Type} (A B : X → X)
    (hA : ∀ z : X, A (A z) = z) (S : X → Bool)
    (hsep : ∀ z : X, S z ≠ S (B (A (B (A z))))) (x : X) :
    repereA S A x ≠ repereB S B (A (B x)) := by
  intro h
  refine hsep (A x) ?_
  rw [← demi_pas A B hA x]
  exact h

/-! ## 4. Le témoin : le cycle à huit états

Les huit états sont énumérés (`z0` … `z7`), le pas du cycle est `succ8`, et
les deux gestes sont les symétries d'axes `0` et `1` :

- `A (x) = -x` : `z0 ↦ z0`, `z1 ↦ z7`, `z2 ↦ z6`, `z3 ↦ z5`, `z4 ↦ z4` ;
- `B (x) = 2 - x` : `z0 ↦ z2`, `z1 ↦ z1`, `z3 ↦ z7`, `z4 ↦ z6`, `z5 ↦ z5`.

Le demi-pas `(BA)²` est alors la rotation d'un quart de tour : `x ↦ x + 4`.
Une description qui distingue `z` de `z + 4` doit donc opposer les quatre
paires `{z0, z4}`, `{z1, z5}`, `{z2, z6}`, `{z3, z7}` : deux choix par
paire, `2⁴ = 16` descriptions. Le noyau compte les 256 descriptions possibles
et confirme le 16.
-/

/-- Les huit états du cycle. -/
inductive Cycle8 where
  | z0 | z1 | z2 | z3 | z4 | z5 | z6 | z7
  deriving DecidableEq

/-- Le rang de l'état, de `0` à `7`. -/
def idx : Cycle8 → Nat
  | .z0 => 0 | .z1 => 1 | .z2 => 2 | .z3 => 3
  | .z4 => 4 | .z5 => 5 | .z6 => 6 | .z7 => 7

/-- Le pas suivant sur le cycle. -/
def succ8 : Cycle8 → Cycle8
  | .z0 => .z1 | .z1 => .z2 | .z2 => .z3 | .z3 => .z4
  | .z4 => .z5 | .z5 => .z6 | .z6 => .z7 | .z7 => .z0

/-- Les huit états, dans l'ordre. -/
def etats : List Cycle8 := [.z0, .z1, .z2, .z3, .z4, .z5, .z6, .z7]

/-- Le geste `A` : la symétrie d'axe `0`, `x ↦ -x`. -/
def A8 : Cycle8 → Cycle8
  | .z0 => .z0 | .z1 => .z7 | .z2 => .z6 | .z3 => .z5
  | .z4 => .z4 | .z5 => .z3 | .z6 => .z2 | .z7 => .z1

/-- Le geste `B` : la symétrie d'axe `1`, `x ↦ 2 - x`. -/
def B8 : Cycle8 → Cycle8
  | .z0 => .z2 | .z1 => .z1 | .z2 => .z0 | .z3 => .z7
  | .z4 => .z6 | .z5 => .z5 | .z6 => .z4 | .z7 => .z3

/-- Le demi-pas sur le cycle : `(BA)²`, soit `x ↦ x + 4`. -/
def demi8 : Cycle8 → Cycle8 := fun x => B8 (A8 (B8 (A8 x)))

/-- Les 256 descriptions possibles : une par motif de huit bits. -/
def descriptions : List (Cycle8 → Bool) :=
  (List.range 256).map (fun n => fun x => (n / 2 ^ idx x) % 2 == 1)

/-- Une description *sépare* le demi-pas quand elle distingue chaque état
de son demi-pas. -/
def separe (S : Cycle8 → Bool) : Bool := etats.all (fun x => S x != S (demi8 x))

/-- Les descriptions qui détectent le demi-pas. -/
def bonnes : List (Cycle8 → Bool) := descriptions.filter separe

/-- `A` est son propre inverse sur le cycle. -/
theorem A8_est_reversible : etats.all (fun x => A8 (A8 x) == x) = true := by decide

/-- `B` est son propre inverse sur le cycle. -/
theorem B8_est_reversible : etats.all (fun x => B8 (B8 x) == x) = true := by decide

/-- Le demi-pas est bien la rotation d'un quart de tour. -/
theorem demi_est_quart_de_tour :
    etats.all (fun x => demi8 x == succ8 (succ8 (succ8 (succ8 x)))) = true := by decide

/-- Il y a 256 descriptions possibles. -/
theorem total_descriptions : descriptions.length = 256 := by decide

/-- **16** descriptions sur 256 détectent le demi-pas. -/
theorem bonnes_descriptions : bonnes.length = 16 := by decide

/-- Les **240** autres descriptions échouent quelque part. -/
theorem descriptions_qui_echouent : descriptions.length - bonnes.length = 240 := by decide

/-- Chacune des 16 bonnes descriptions détecte effectivement le demi-pas :
les deux réponses diffèrent quand `B` a été fait en premier. -/
theorem bonnes_detectent_le_demi_pas :
    bonnes.all (fun S => etats.all (fun x => S (A8 x) != S (B8 (A8 (B8 x))))) = true := by decide

end Serre100
