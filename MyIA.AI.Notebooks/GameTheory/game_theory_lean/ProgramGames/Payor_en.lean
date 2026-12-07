/-
Payor's lemma — Payorian cooperation on Kripke frames
=====================================================

Source read in the archived copy of the post « Payorian cooperation is
easy with Kripke frames » (transhumanist_atom_understander, Alignment
Forum, 2026-03-09). Issue #29739, daughter of #26985.

## Scope

**Payor's lemma** itself — the arithmetical statement `□(□A → B) → A`
quoted by the `Dynamics-04c` notebook — is **not** proved here. This
module carries the **semantic** proof of cooperation that the post
builds on a frame, and nothing more.

## What the source establishes, and how

The Löbian FairBot cooperates when the opponent's cooperation is
provable: `P ↔ □Q`. The **Payorian** FairBot cooperates when its own
provable cooperation entails the opponent's:

    P ↔ □(□P → Q)

where `P` reads « the FairBot cooperates » and `Q` « its opponent
cooperates». The arrow in `□P → Q` is material implication, not
dependence.

The proof of the source is **semantic**: assume `¬P` at the root `w0`,
write down what this imposes on a Kripke frame, and look for the
contradiction.

  - against CooperateBot (`□Q` at the root): `¬P` gives a visible world
    `w1` where `□P` and `¬Q`; `□Q` at the root gives `Q` in `w1`;
  - against another Payorian FairBot (`□(Q ↔ □(□Q → P))` at the root):
    the same `w1` carries the opponent's clause too; `¬Q` there gives a
    world `w2` visible from `w1` where `□Q` and `¬P`; `□P` in `w1` gives
    `P` in `w2`.

No Lob sentence, no Lob theorem: that is the point of the post, the
contradiction is found « mechanically » at depth two.

## Three facts measured in this module

1. **No property of the frame is used.** The source notes that the
   visibility of a provability frame is transitive. Here the proof pulls
   no world out of a negation: it builds `□P` at the root under the
   necessity, and both theorems hold on every frame — neither
   transitivity, nor seriality, nor reflexivity.
2. **The proof is constructive**: the four cooperation theorems depend
   on no axiom (`#print axioms`); the witness depends on `propext`
   alone.
3. **The opponent's clause is needed**: `payor_mutual_needs_opponent`
   gives a two-world frame where the row player satisfies its clause,
   defects, and where the opponent's clause is not provable at the root.

## Why a semantics, and not the `ModalProvability` interface

`ProgramGames.FairBot` measures (T4, #26945) that its interface
degenerates as soon as it carries the Lob schema: every instance boxes
every proposition (`every_instance_boxes_everything`). A statement of
the lemma in that interface would be vacuously true there and would
teach nothing. The model below is therefore the semantics of the
source: worlds, a visibility relation, propositions read as predicates
on worlds. The correspondence with real provability (the transitive,
converse well-founded frames of GL) remains cited, not proved here. The
witness frame itself is shown to be GL: `twoWorldFrame_trans` and
`twoWorldFrame_converse_wf`.

## Reading the statements

`knec F p w` reads « `p` holds in every world visible from `w` ». The
structure `PayorDuel` gathers the premises of the source at the root
`w`: the FairBot's clause (`row`) and, under a necessity, its
opponent's clause (`col`). No axiom, no `sorry`.
-/

import Mathlib.Tactic

namespace ProgramGames_en

/-! ## Kripke frame and necessity -/

/-- A frame: worlds and a visibility relation. -/
structure KripkeFrame where
  /-- The set of possible worlds. -/
  World : Type
  /-- `sees w v`: `v` is visible from `w`. -/
  sees : World → World → Prop

/-- Necessity on a frame: `p` holds in every world visible from `w`. -/
def knec {F : KripkeFrame} (p : F.World → Prop) (w : F.World) : Prop :=
  ∀ v, F.sees w v → p v

/-- Necessity distributes over modus ponens under the box. -/
theorem knec_imp {F : KripkeFrame} {p q : F.World → Prop} {w : F.World}
    (h : knec (fun v => p v → q v) w) (hp : knec p w) : knec q w :=
  fun v hv => h v hv (hp v hv)

/-! ## The Payorian clause and the opponent's clause -/

variable {F : KripkeFrame}

/-- The Payorian FairBot's clause, at a world: it cooperates if its
provable cooperation entails the opponent's cooperation. -/
def payorClause (P Q : F.World → Prop) (w : F.World) : Prop :=
  P w ↔ knec (fun v => knec P v → Q v) w

/-- The clause of an opponent that is Payorian too, read at a world:
the roles of `P` and `Q` are swapped. -/
def payorOpponentClause (P Q : F.World → Prop) (w : F.World) : Prop :=
  Q w ↔ knec (fun v => knec Q v → P v) w

/-- Premises of the source, at the root `w`: the FairBot's clause, and
its opponent's clause under a necessity. -/
structure PayorDuel (F : KripkeFrame) (P Q : F.World → Prop) (w : F.World) where
  /-- The row player is a Payorian FairBot. -/
  row : payorClause P Q w
  /-- The opponent's clause is provable at the root. -/
  col : knec (payorOpponentClause P Q) w

/-! ## Payorian FairBot against CooperateBot -/

/-- **FairBot plays fair**: against an opponent that cooperates provably
(`□Q` at the root), the Payorian FairBot cooperates. Proof of the
source: `□Q` makes the implication `□P → Q` necessary in every visible
world. -/
theorem payor_fair_to_cooperateBot {P Q : F.World → Prop} {w : F.World}
    (hP : payorClause P Q w) (hQ : knec Q w) : P w :=
  hP.mpr (fun v hv _ => hQ v hv)

/-! ## Two Payorian FairBots cooperate with each other -/

/-- **Mutual cooperation** (proof of the source, premises at the root):
if the row player is a Payorian FairBot and if the opponent's clause is
necessary at the root, the row player cooperates.

Proof: we establish `□(□P → Q)` at the root. At a visible world `v`,
the opponent's clause says `Q v ↔ □(□Q → P)`; the right-hand side is
built without asking whether `Q` holds there: at a world `u` visible
from `v`, `P u` comes from `□P` in `v`. This is the line « `□P` in
`w1` gives `P` in `w2` » of the post. -/
theorem payor_mutual_cooperation {P Q : F.World → Prop} {w : F.World}
    (hP : payorClause P Q w) (hQ : knec (payorOpponentClause P Q) w) : P w :=
  hP.mpr (fun v hv hboxP => (hQ v hv).mpr (fun u hvu _ => hboxP u hvu))

/-- Same statement, read as a duel. -/
theorem PayorDuel.rowCooperates {P Q : F.World → Prop} {w : F.World}
    (d : PayorDuel F P Q w) : P w :=
  payor_mutual_cooperation d.row d.col

/-- By symmetry of the roles, the opponent's clause being a Payorian
FairBot's clause too, the opponent cooperates as soon as the row
player's clause is necessary at the root. -/
theorem payor_mutual_cooperation_symm {P Q : F.World → Prop} {w : F.World}
    (hQ : payorOpponentClause P Q w) (hP : knec (payorClause P Q) w) : Q w :=
  payor_mutual_cooperation (F := F) (P := Q) (Q := P) hQ hP

/-! ## The opponent's clause is needed -/

/-- Two-world witness frame: only `1` is visible from `0`. -/
def twoWorldFrame : KripkeFrame where
  World := Fin 2
  sees a b := a = 0 ∧ b = 1

/-- The root of the witness frame. -/
def twoWorldRoot : twoWorldFrame.World := (0 : Fin 2)

/-- The other world, the only one visible from the root. -/
def twoWorldOther : twoWorldFrame.World := (1 : Fin 2)

/-- On this frame, a Payorian FairBot whose opponent never cooperates
satisfies its clause and defects: the opponent's clause is not necessary
at the root, so the lemma does not apply. -/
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

/-! ## The bare form `□(□A → B) → A` is not valid -/

/-- On the witness frame, visibility is transitive: no pair of arrows
composes, `1` sees nothing. -/
theorem twoWorldFrame_trans : IsTrans twoWorldFrame.World twoWorldFrame.sees := by
  refine ⟨fun a b c hab hbc => ?_⟩
  have h1 : b = (1 : Fin 2) := hab.2
  have h0 : b = (0 : Fin 2) := hbc.1
  rw [h1] at h0
  exact absurd h0 (by decide : (1 : Fin 2) ≠ (0 : Fin 2))

/-- On the witness frame, the converse relation is well-founded: only `0`
has a predecessor (`1`), which has none. -/
theorem twoWorldFrame_converse_wf :
    WellFounded (fun a b : twoWorldFrame.World => twoWorldFrame.sees b a) := by
  refine ⟨fun _ => Acc.intro _ (fun y hy => Acc.intro _ (fun z hz => ?_))⟩
  have hy1 : y = (1 : Fin 2) := hy.2
  rw [hy1] at hz
  exact absurd hz.1 (by decide : (1 : Fin 2) ≠ (0 : Fin 2))

/-- **Countermodel**: the bare form `□(□A → B) → A` is not valid on a
GL frame. With `A` true in the other world only and `B` always true,
`□(□A → B)` holds at the root and `A` is false there. -/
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

end ProgramGames_en
