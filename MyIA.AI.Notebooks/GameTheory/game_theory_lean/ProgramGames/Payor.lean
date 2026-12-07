/-
Lemme de Payor — coopération payorienne sur cadres de Kripke
=============================================================

Source lue dans la copie archivée du billet « Payorian cooperation is easy
with Kripke frames » (transhumanist_atom_understander, Alignment Forum,
2026-03-09). Issue #29739, fille de #26985.

## Périmètre

Le **lemme de Payor** lui-même — l'énoncé arithmétique
`□(□A → B) → A`, que le carnet `Dynamics-04c` cite — n'est **pas**
prouvé ici. Ce module porte la preuve **sémantique** de la coopération
que le billet construit sur un cadre, et rien de plus.

## Ce que la source établit, et comment

Le FairBot löbien coopère quand la coopération de l'adversaire est
prouvable : `P ↔ □Q`. Le FairBot **payorien** coopère quand sa propre
coopération prouvable entraîne celle de l'adversaire :

    P ↔ □(□P → Q)

où `P` lit « le FairBot coopère » et `Q` « son adversaire coopère ». La
flèche de `□P → Q` est l'implication matérielle, pas une dépendance.

La preuve de la source est **sémantique** : on suppose `¬P` à la racine
`w0`, on écrit ce que cela impose sur un cadre de Kripke, et l'on
cherche la contradiction.

  - contre CooperateBot (`□Q` à la racine) : `¬P` donne un monde `w1`
    visible où `□P` et `¬Q` ; `□Q` à la racine donne `Q` en `w1` ;
  - contre un autre FairBot payorien (`□(Q ↔ □(□Q → P))` à la racine) :
    le même `w1` porte en plus la clause adverse ; `¬Q` y donne un monde
    `w2` visible de `w1` où `□Q` et `¬P` ; `□P` en `w1` donne `P` en `w2`.

Aucune phrase de Löb, aucun théorème de Löb : c'est le point du billet,
la contradiction se trouve « mécaniquement » à profondeur deux.

## Trois constats mesurés dans ce module

1. **Aucune propriété du cadre n'est utilisée.** La source note que la
   visibilité d'un cadre de prouvabilité est transitive. Ici la preuve
   ne tire aucun monde d'une négation : elle construit `□P` à la racine
   sous la nécessité, et les deux théorèmes valent sur tout cadre —
   ni transitivité, ni sérialité, ni réflexion.
2. **La preuve est constructive** : les quatre théorèmes de coopération ne
   dépendent d'aucun axiome (`#print axioms`) ; le témoin dépend de
   `propext` seul.
3. **La clause adverse est nécessaire** : `payor_mutual_needs_opponent`
   donne un cadre à deux mondes où le camp ligne satisfait sa clause,
   dévie, et où la clause adverse n'est pas prouvable à la racine.

## Pourquoi une sémantique, et non l'interface `ModalProvability`

`ProgramGames.FairBot` mesure (T4, #26945) que son interface dégénère
dès qu'elle porte le schéma de Löb : toute instance boote toute
proposition (`every_instance_boxes_everything`). Un énoncé du lemme dans
cette interface y serait vrai de vacuité et n'apprendrait rien. Le
modèle ci-dessous est donc la sémantique de la source : des mondes, une
relation de visibilité, des propositions lues comme prédicats de mondes.
La correspondance avec la prouvabilité réelle (les cadres transitifs
converse bien fondés de la logique GL) reste citée, pas prouvée ici. Le
cadre témoin, lui, est montré GL : `twoWorldFrame_trans` et
`twoWorldFrame_converse_wf`.

## Lecture des énoncés

`knec F p w` se lit « `p` est vrai en tout monde visible de `w` ». La
structure `PayorDuel` rassemble les prémisses de la source à la racine
`w` : la clause du FairBot (`row`) et, sous une nécessité, la clause de
son adversaire (`col`). Aucun axiome, aucun `sorry`.
-/

import Mathlib.Tactic

namespace ProgramGames

/-! ## Cadre de Kripke et nécessité -/

/-- Un cadre : des mondes et une relation de visibilité. -/
structure KripkeFrame where
  /-- L'ensemble des mondes possibles. -/
  World : Type
  /-- `sees w v` : `v` est visible depuis `w`. -/
  sees : World → World → Prop

/-- Nécessité sur un cadre : `p` vaut en tout monde visible de `w`. -/
def knec {F : KripkeFrame} (p : F.World → Prop) (w : F.World) : Prop :=
  ∀ v, F.sees w v → p v

/-- La nécessité se distribue sur la règle de modus ponens sous la boîte. -/
theorem knec_imp {F : KripkeFrame} {p q : F.World → Prop} {w : F.World}
    (h : knec (fun v => p v → q v) w) (hp : knec p w) : knec q w :=
  fun v hv => h v hv (hp v hv)

/-! ## La clause payorienne et la clause de l'adversaire -/

variable {F : KripkeFrame}

/-- La clause du FairBot payorien, en un monde : il coopère si sa
coopération prouvable entraîne la coopération de l'adversaire. -/
def payorClause (P Q : F.World → Prop) (w : F.World) : Prop :=
  P w ↔ knec (fun v => knec P v → Q v) w

/-- La clause d'un adversaire lui-même payorien, lue en un monde : les
rôles de `P` et `Q` sont échangés. -/
def payorOpponentClause (P Q : F.World → Prop) (w : F.World) : Prop :=
  Q w ↔ knec (fun v => knec Q v → P v) w

/-- Prémisses de la source, à la racine `w` : la clause du FairBot, et
la clause de son adversaire sous une nécessité. -/
structure PayorDuel (F : KripkeFrame) (P Q : F.World → Prop) (w : F.World) where
  /-- Le camp ligne est un FairBot payorien. -/
  row : payorClause P Q w
  /-- La clause adverse est prouvable à la racine. -/
  col : knec (payorOpponentClause P Q) w

/-! ## FairBot payorien contre CooperateBot -/

/-- **FairBot joue juste** : contre un adversaire qui coopère de façon
prouvable (`□Q` à la racine), le FairBot payorien coopère. Preuve de la
source : `□Q` rend l'implication `□P → Q` nécessaire en tout monde
visible. -/
theorem payor_fair_to_cooperateBot {P Q : F.World → Prop} {w : F.World}
    (hP : payorClause P Q w) (hQ : knec Q w) : P w :=
  hP.mpr (fun v hv _ => hQ v hv)

/-! ## Deux FairBot payoriens coopèrent entre eux -/

/-- **Coopération mutuelle** (preuve de la source, prémisses à la racine) :
si le camp ligne est un FairBot payorien et si la clause de l'adversaire
est nécessaire à la racine, le camp ligne coopère.

Preuve : on établit `□(□P → Q)` à la racine. En un monde visible `v`,
la clause adverse dit `Q v ↔ □(□Q → P)` ; le membre de droite se
construit sans chercher à savoir si `Q` y est vrai : en un monde `u`
visible de `v`, `P u` vient de `□P` en `v`. C'est la ligne « `□P` en
`w1` donne `P` en `w2` » du billet. -/
theorem payor_mutual_cooperation {P Q : F.World → Prop} {w : F.World}
    (hP : payorClause P Q w) (hQ : knec (payorOpponentClause P Q) w) : P w :=
  hP.mpr (fun v hv hboxP => (hQ v hv).mpr (fun u hvu _ => hboxP u hvu))

/-- Même énoncé sous la forme d'un duel. -/
theorem PayorDuel.rowCooperates {P Q : F.World → Prop} {w : F.World}
    (d : PayorDuel F P Q w) : P w :=
  payor_mutual_cooperation d.row d.col

/-- Par symétrie des rôles, la clause adverse étant elle aussi celle d'un
FairBot payorien, l'adversaire coopère dès que la clause du camp ligne
est nécessaire à la racine. -/
theorem payor_mutual_cooperation_symm {P Q : F.World → Prop} {w : F.World}
    (hQ : payorOpponentClause P Q w) (hP : knec (payorClause P Q) w) : Q w :=
  payor_mutual_cooperation (F := F) (P := Q) (Q := P) hQ hP

/-! ## La clause adverse est nécessaire -/

/-- Cadre témoin à deux mondes : seul `1` est visible depuis `0`. -/
def twoWorldFrame : KripkeFrame where
  World := Fin 2
  sees a b := a = 0 ∧ b = 1

/-- La racine du cadre témoin. -/
def twoWorldRoot : twoWorldFrame.World := (0 : Fin 2)

/-- L'autre monde, seul visible depuis la racine. -/
def twoWorldOther : twoWorldFrame.World := (1 : Fin 2)

/-- Sur ce cadre, un FairBot payorien dont l'adversaire ne coopère jamais
satisfait sa clause et dévie : la clause adverse n'est pas nécessaire à
la racine, donc le lemme ne s'applique pas. -/
theorem payor_mutual_needs_opponent :
    payorClause (fun _ : twoWorldFrame.World => False)
      (fun _ : twoWorldFrame.World => False) twoWorldRoot
      ∧ ¬ (fun _ : twoWorldFrame.World => False) twoWorldRoot
      ∧ ¬ knec (payorOpponentClause (fun _ : twoWorldFrame.World => False)
          (fun _ : twoWorldFrame.World => False)) twoWorldRoot := by
  have hnoExit (u : twoWorldFrame.World) (hu : twoWorldFrame.sees twoWorldOther u) : False := by
    have h1 : (1 : Fin 2) = 0 := hu.1
    exact absurd h1 (by decide)
  have hdead : knec (fun _ : twoWorldFrame.World => False) twoWorldOther :=
    fun u hu => hnoExit u hu
  have hsee : twoWorldFrame.sees twoWorldRoot twoWorldOther := ⟨rfl, rfl⟩
  refine ⟨?_, fun h => h, fun h => ?_⟩
  · constructor
    · intro h
      exact fun _ _ _ => h
    · intro h
      exact h twoWorldOther hsee hdead
  · exact (h twoWorldOther hsee).mpr (fun u hu _ => hnoExit u hu)

/-! ## La forme nue `□(□A → B) → A` n'est pas valide -/

/-- Sur le cadre témoin, la visibilité est transitive : aucune paire de
flèches ne se compose, `1` ne voit rien. -/
theorem twoWorldFrame_trans : IsTrans twoWorldFrame.World twoWorldFrame.sees := by
  refine ⟨fun a b c hab hbc => ?_⟩
  have h1 : b = (1 : Fin 2) := hab.2
  have h0 : b = (0 : Fin 2) := hbc.1
  rw [h1] at h0
  exact absurd h0 (by decide : (1 : Fin 2) ≠ (0 : Fin 2))

/-- Sur le cadre témoin, la relation converse est bien fondée : seul `0`
a un prédécesseur (`1`), qui n'en a aucun. -/
theorem twoWorldFrame_converse_wf :
    WellFounded (fun a b : twoWorldFrame.World => twoWorldFrame.sees b a) := by
  refine ⟨fun _ => Acc.intro _ (fun y hy => Acc.intro _ (fun z hz => ?_))⟩
  have hy1 : y = (1 : Fin 2) := hy.2
  rw [hy1] at hz
  exact absurd hz.1 (by decide : (1 : Fin 2) ≠ (0 : Fin 2))

/-- **Contre-modèle** : la forme nue `□(□A → B) → A` n'est pas valide
sur un cadre de GL. Avec `A` vrai dans l'autre monde seulement et `B`
toujours vrai, `□(□A → B)` tient à la racine et `A` y est faux. -/
theorem payor_bare_form_not_valid :
    knec (fun v => (knec (fun v => v = twoWorldOther) v → True)) twoWorldRoot
      ∧ ¬ (fun v => v = twoWorldOther) twoWorldRoot := by
  refine ⟨fun _ _ _ => trivial, fun h => ?_⟩
  have h2 : (0 : Fin 2) = 1 := h
  exact absurd h2 (by decide)

#print axioms payor_fair_to_cooperateBot
#print axioms payor_mutual_cooperation
#print axioms PayorDuel.rowCooperates
#print axioms payor_mutual_cooperation_symm
#print axioms payor_mutual_needs_opponent
#print axioms twoWorldFrame_trans
#print axioms twoWorldFrame_converse_wf
#print axioms payor_bare_form_not_valid

end ProgramGames
