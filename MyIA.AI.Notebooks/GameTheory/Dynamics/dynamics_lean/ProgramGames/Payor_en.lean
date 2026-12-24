/-
Payor's lemma — statement, proof, and Payorian cooperation
===========================================================

Two sources, read in their archived copies, and a vocabulary to keep
apart.

## Sources

1. Andrew Critch, « Modal Fixpoint Cooperation without Löb's Theorem »,
   Alignment Forum, 2023-02-05 (post `2WpPRrqrFQa6n2x3W`). It states
   **Payor's lemma**, proves it in six lines, and derives from it the
   cooperation of a group of three agents. It is the source of the
   syntactic part of this module.
2. transhumanist_atom_understander, « Payorian cooperation is easy with
   Kripke frames », Alignment Forum, 2026-03-09. It proves
   **semantically**, on a Kripke frame, that two Payorian FairBots
   cooperate. It is the source of the semantic part.

Issue #29739, daughter of #26985.

## Lemma and clause: two statements the `Dynamics-04c` notebook conflated

The **lemma** is a rule with one variable: « Lemma: If ⊢□(□x →x) →x
then ⊢x » (source 1). Its proof uses nothing but « necessitation and
distributivity », that is, what this module calls the necessitation of a
proof system (`Prov.nec`) and its distributivity (`Prov.dist`): no axiom
4, no fixpoint, no Löb theorem. This is `payorLemma`.

The **Payorian FairBot's clause** is a definition of a bot, with two
variables: `P ↔ □(□P → Q)` (source 2), where `P` reads « the FairBot
cooperates » and `Q` « its opponent cooperates ». The bare statement
`□(□A → B) → A` is that clause stripped of its converse. It is not a
theorem, and this module measures it twice: `payor_bare_form_not_valid`
gives a Kripke countermodel, and `payor_hypothesis_not_derivable` shows
that the hypothesis of the lemma — of which the bare statement is the
instance `B := A` — is not derivable in `Der`. When the opponent is the
FairBot itself, the clause becomes `P ↔ □(□P → P)`: its converse is the
hypothesis of the lemma, which concludes `⊢ P`. This is
`payor_self_cooperation`, and source 2 gives the semantic proof of it
that this module instruments below.

## Three facts measured on the semantic part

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

## What the syntactic part adds

`payorLemma`, `Prov.box`, `Prov.prod`, `payor_cooperation`,
`payor_self_cooperation` and `Der.sound` depend on no axiom
(`#print axioms`). The two countermodels `payor_hypothesis_not_derivable`
and `der_fal_not` depend on `propext` alone, at the same level as the
existing semantic witness. No `sorry`.

## Why a minimal relation `Der`, and not the `ModalProvability` interface

`ProgramGames.FairBot` measures (T4, #26945) that its interface
degenerates as soon as it carries the Löb schema: every instance boxes
every proposition (`every_instance_boxes_everything`). A statement of the
lemma in that interface would be vacuously true there and would teach
nothing. The lemma is therefore stated on `Der`, where it is not empty:
its hypothesis is not derivable there (`payor_hypothesis_not_derivable`).
The semantic part is the semantics of source 2: worlds, a visibility
relation, propositions read as predicates on worlds. The correspondence
with real provability (the transitive, converse well-founded frames of
GL) remains cited, not proved here. The witness frame itself is shown to
be GL: `twoWorldFrame_trans` and `twoWorldFrame_converse_wf`.

## Reading the statements

`knec F p w` reads « `p` holds in every world visible from `w` ». The
structure `PayorDuel` gathers the premises of source 2 at the root
`w`: the FairBot's clause (`row`) and, under a necessity, its
opponent's clause (`col`). `Der φ` reads « `φ` is derivable » in the
minimal system K (tautologies, modus ponens, axiom K, necessitation);
`Prov` is a proof system seen through its necessitation and
distributivity only. No axiom, no `sorry`.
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

/-! ## Payor's lemma: syntax

Declared pedagogical copy, motive: provability modal logic already
exists in the neighbouring lake `formal_logic_lean` (Hilbert systems of
`FormalLogic.ModalZoo`, Löb schema of `FormalLogic.GLBridge`, Löb proof of
`FormalLogic.FairBotLoeb`). This lake cannot import it: two lakes do not
import each other, and the toolchains differ (4.33.0 here, 4.33.1 there).
The relation `Der` below therefore redefines, reduced to what the lemma
requires, what `ModalZoo` calls a Hilbert system K — a tautology schema,
axiom K, modus ponens and necessitation. The Löb schema
(`FormalLogic.GLBridge.loeb_schema`) is cited, never taken over: Payor's
lemma does not need it. -/

/-- Modal formula: numbered atom, true or false constant, implication,
conjunction, box. -/
inductive ModalForm : Type where
  | atom : Nat → ModalForm
  | ver : ModalForm
  | fal : ModalForm
  | imp : ModalForm → ModalForm → ModalForm
  | conj : ModalForm → ModalForm → ModalForm
  | box : ModalForm → ModalForm

/- Notations local to this module: `⟶` is material implication between
formulas, `□` the box of a proof system, `∧` the conjunction of modal
formulas (it coexists with `And` of `Prop`; overload resolution is
decided by the type). -/
infixr:65 " ⟶ " => ModalForm.imp
prefix:100 "□" => ModalForm.box
infixr:68 " ∧ " => ModalForm.conj

/-- Propositional value of a formula under a valuation `v` of its
leaves: an atom and a subformula under a box are read in `v`, the rest
is computed. -/
def veval (v : ModalForm → Prop) : ModalForm → Prop
  | ModalForm.atom a => v (ModalForm.atom a)
  | ModalForm.box a => v (ModalForm.box a)
  | ModalForm.ver => True
  | ModalForm.fal => False
  | ModalForm.imp a b => veval v a → veval v b
  | ModalForm.conj a b => veval v a ∧ veval v b

/-- A tautology: true under every valuation of its leaves. -/
@[reducible] def Taut (φ : ModalForm) : Prop := ∀ v : ModalForm → Prop, veval v φ

/-- Derivability in the minimal system K: tautology schema, modus
ponens, axiom K, necessitation. No other rule. -/
inductive Der : ModalForm → Prop where
  /-- Every propositional tautology is derivable. -/
  | taut {φ : ModalForm} (h : Taut φ) : Der φ
  /-- Modus ponens. -/
  | mp {φ ψ : ModalForm} (h₁ : Der (φ ⟶ ψ)) (h₂ : Der φ) : Der ψ
  /-- Axiom K: the box distributes over implication. -/
  | k {φ ψ : ModalForm} : Der (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ))
  /-- Necessitation: if `⊢ φ` then `⊢ □φ`. -/
  | nec {φ : ModalForm} (h : Der φ) : Der (□φ)

/-- The syllogism: a propositional tautology, hence derivable without
any use of the box. -/
theorem Der.trans {a b c : ModalForm} (h₁ : Der (a ⟶ b)) (h₂ : Der (b ⟶ c)) :
    Der (a ⟶ c) := by
  have t : Der ((b ⟶ c) ⟶ ((a ⟶ b) ⟶ (a ⟶ c))) :=
    Der.taut (fun _ hbc hab ha => hbc (hab ha))
  exact Der.mp (Der.mp t h₂) h₁

/-- A proof system `□` as Payor's lemma requires it: a translation of
formulas, necessitation and distributivity K. Nothing more is
required — neither axiom 4, nor the Löb schema, nor a fixpoint. -/
structure Prov where
  /-- The translation of a formula by the system's box. -/
  ap : ModalForm → ModalForm
  /-- Necessitation: `⊢ φ` gives `⊢ □φ`. -/
  nec : ∀ {x : ModalForm}, Der x → Der (ap x)
  /-- Distributivity: `⊢ □(φ → ψ) → (□φ → □ψ)`. -/
  dist : ∀ {x y : ModalForm}, Der (ap (x ⟶ y) ⟶ (ap x ⟶ ap y))

/-- **Payor's lemma** (source 1): if `⊢ □(□x → x) → x` then `⊢ x`. The
proof follows the lines of the source: `x → (□x → x)` by tautology
(`A → (B → A)`); `□x → □(□x → x)` by necessitation and distributivity;
`□x → x` by modus ponens with the hypothesis; `□(□x → x)` by
necessitation; `x` by modus ponens. Neither axiom 4, nor a fixpoint, nor
Löb. -/
theorem payorLemma (m : Prov) {x : ModalForm} (h : Der (m.ap (m.ap x ⟶ x) ⟶ x)) :
    Der x := by
  have h1 : Der (x ⟶ (m.ap x ⟶ x)) := Der.taut (fun _ hx _ => hx)
  have h2 : Der (m.ap x ⟶ m.ap (m.ap x ⟶ x)) := Der.mp m.dist (m.nec h1)
  have h4 : Der (m.ap x ⟶ x) := Der.trans h2 h
  have h5 : Der (m.ap (m.ap x ⟶ x)) := m.nec h4
  exact Der.mp h h5

/-- The syntactic box is a proof system in the sense of `Prov`. -/
def Prov.box : Prov where
  ap φ := ModalForm.box φ
  nec := Der.nec
  dist := Der.k

/-- Product of two proof systems: `□₁₂x` is the conjunction of `□₁x` and
`□₂x`. It still satisfies necessitation and distributivity — which is
what allows reading `□_E` of source 1 as a proof system in its own
right. -/
def Prov.prod (m₁ m₂ : Prov) : Prov where
  ap φ := m₁.ap φ ∧ m₂.ap φ
  nec {x} h := by
    have t : Der (m₁.ap x ⟶ (m₂.ap x ⟶ (m₁.ap x ∧ m₂.ap x))) :=
      Der.taut (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
    exact Der.mp (Der.mp t (m₁.nec h)) (m₂.nec h)
  dist {x y} := by
    have t : Der ((m₁.ap (x ⟶ y) ⟶ (m₁.ap x ⟶ m₁.ap y)) ⟶
        ((m₂.ap (x ⟶ y) ⟶ (m₂.ap x ⟶ m₂.ap y)) ⟶
          ((m₁.ap (x ⟶ y) ∧ m₂.ap (x ⟶ y)) ⟶
            ((m₁.ap x ∧ m₂.ap x) ⟶ (m₁.ap y ∧ m₂.ap y))))) :=
      Der.taut (fun _ h₁ h₂ ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ => ⟨h₁ hp₁ hq₁, h₂ hp₂ hq₂⟩)
    exact Der.mp (Der.mp t m₁.dist) m₂.dist

/-- The statement « everyone cooperates », `E = A ∧ B ∧ C` of source 1,
associated to the right. -/
def tripleAct (A B C : ModalForm) : ModalForm := A ∧ (B ∧ C)

/-- The reading of `□_E` by three proof systems: `□_A x ∧ (□_B x ∧
`□_C x)`. Definitionally `(Prov.prod mA (Prov.prod mB mC)).ap`. -/
def tripleBox (mA mB mC : Prov) (φ : ModalForm) : ModalForm :=
  mA.ap φ ∧ (mB.ap φ ∧ mC.ap φ)

/-- Steps 4 and 5 of source 1: from `⊢ □_i Ψ → X_i` for the three agents
one derives `⊢ □_E Ψ → A ∧ B ∧ C` — the combination by `∧`, then the
reading by the definition of `E` and of `□_E`. -/
theorem prov_conj_hyp (mA mB mC : Prov) (Ψ A B C : ModalForm)
    (hA : Der (mA.ap Ψ ⟶ A)) (hB : Der (mB.ap Ψ ⟶ B)) (hC : Der (mC.ap Ψ ⟶ C)) :
    Der (tripleBox mA mB mC Ψ ⟶ tripleAct A B C) := by
  have eA : Der (tripleBox mA mB mC Ψ ⟶ mA.ap Ψ) := Der.taut (fun _ h => h.1)
  have eB : Der (tripleBox mA mB mC Ψ ⟶ mB.ap Ψ) := Der.taut (fun _ h => h.2.1)
  have eC : Der (tripleBox mA mB mC Ψ ⟶ mC.ap Ψ) := Der.taut (fun _ h => h.2.2)
  have t : Der ((tripleBox mA mB mC Ψ ⟶ A) ⟶ ((tripleBox mA mB mC Ψ ⟶ B) ⟶
      ((tripleBox mA mB mC Ψ ⟶ C) ⟶
        (tripleBox mA mB mC Ψ ⟶ tripleAct A B C)))) :=
    Der.taut (fun _ ha hb hc hH => ⟨ha hH, hb hH, hc hH⟩)
  exact Der.mp (Der.mp (Der.mp t (Der.trans eA hA)) (Der.trans eB hB)) (Der.trans eC hC)

/-- **Theorem of source 1**: three agents each satisfying
`⊢ □_i(□_E E → E) → X_i` all three cooperate, `⊢ E`. The proof is that of
the source: `prov_conj_hyp` (its steps 4 and 5) gives
`⊢ □_E(□_E E → E) → E`, then `payorLemma` (its step 6) concludes, with
`□_E` read as the product `Prov.prod`. The source supposes the three
systems extend Peano Arithmetic; the proof uses only necessitation and
distributivity, and this module asks only for that. -/
theorem payor_cooperation (mA mB mC : Prov) (A B C : ModalForm)
    (hA : Der (mA.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ A))
    (hB : Der (mB.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ B))
    (hC : Der (mC.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ C)) :
    Der (tripleAct A B C) :=
  payorLemma (m := Prov.prod mA (Prov.prod mB mC))
    (prov_conj_hyp mA mB mC _ A B C hA hB hC)

/-- The diagonal case of source 2, in syntax: if the Payorian FairBot's
clause is a theorem in both directions (`x → □(□x → x)` and
`□(□x → x) → x`), the bot cooperates, `⊢ x`. The converse of the clause is
the hypothesis of the lemma, applied to the syntactic proof system. -/
theorem payor_self_cooperation {x : ModalForm}
    (h : Der (x ⟶ □(□x ⟶ x)) ∧ Der (□(□x ⟶ x) ⟶ x)) : Der x :=
  payorLemma Prov.box h.2

/-! ## Soundness: what `Der` establishes holds on every frame -/

/-- Kripke semantics of modal formulas: `denote F val φ w` reads `φ` at
world `w` of frame `F`, under the valuation `val` of atoms; the box is
the necessity `knec`. -/
def denote (F : KripkeFrame) (val : F.World → Nat → Bool) :
    ModalForm → F.World → Prop
  | ModalForm.atom a, w => val w a = true
  | ModalForm.ver, _ => True
  | ModalForm.fal, _ => False
  | ModalForm.imp a b, w => denote F val a w → denote F val b w
  | ModalForm.conj a b, w => denote F val a w ∧ denote F val b w
  | ModalForm.box a, w => knec (fun v => denote F val a v) w

/-- At world `w`, the semantic reading of a formula is its propositional
value under the valuation sending each leaf to its own reading at `w`.
This is the bridge between `Taut` and the semantics. -/
theorem denote_eq_veval (F : KripkeFrame) (val : F.World → Nat → Bool) (w : F.World) :
    ∀ φ : ModalForm, denote F val φ w ↔ veval (fun ψ => denote F val ψ w) φ
  | ModalForm.atom _ => .rfl
  | ModalForm.ver => .rfl
  | ModalForm.fal => .rfl
  | ModalForm.imp a b => imp_congr (denote_eq_veval F val w a) (denote_eq_veval F val w b)
  | ModalForm.conj a b => and_congr (denote_eq_veval F val w a) (denote_eq_veval F val w b)
  | ModalForm.box _ => .rfl

/-- **Soundness**: every formula derivable in `Der` is true at every
world of every Kripke frame, for every valuation of the atoms.
Constructive proof by induction on the derivation, no axiom. The box is
read there as necessity, with no assumption on the visibility
relation. -/
theorem Der.sound {φ : ModalForm} (d : Der φ) :
    ∀ (F : KripkeFrame) (val : F.World → Nat → Bool) (w : F.World), denote F val φ w := by
  induction d with
  | taut h => exact fun F val w => (denote_eq_veval F val w _).2 (h _)
  | mp _ _ ih₁ ih₂ => exact fun F val w => ih₁ F val w (ih₂ F val w)
  | k => exact fun F val w hkd hk => knec_imp hkd hk
  | nec _ ih => exact fun F val w v hv => ih F val v

/-- A countermodel refutes derivability. -/
theorem Der.not_of_countermodel {F : KripkeFrame} {val : F.World → Nat → Bool}
    {w : F.World} {φ : ModalForm} (h : ¬ denote F val φ w) : ¬ Der φ :=
  fun d => h (d.sound F val w)

/-- Decidability of equality on the worlds of the witness frame. Instance
resolution does not see through the `def` `twoWorldFrame`; the local
instance is needed. -/
local instance : DecidableEq twoWorldFrame.World := fun a b => instDecidableEqFin 2 a b

/-- Witness valuation on the two-world frame: the atom is true in the
other world only. -/
def leafVal : twoWorldFrame.World → Nat → Bool := fun w _ => decide (w = twoWorldOther)

/-- **The hypothesis of the lemma is not a theorem.** For `x` the atom
`0`, `□(□x → x) → x` is not derivable: on the witness frame, `□(□x → x)`
is true at the root and `x` is false there. The lemma therefore does not
turn an empty truth into a conclusion; it turns a hypothesis proper to
the bot into a conclusion. It is also the instance `B := A` of the bare
form `□(□A → B) → A`, which is not derivable either. -/
theorem payor_hypothesis_not_derivable :
    ¬ Der (□(□(ModalForm.atom 0) ⟶ ModalForm.atom 0) ⟶ ModalForm.atom 0) := by
  intro d
  have hroot : leafVal twoWorldRoot 0 = true :=
    d.sound twoWorldFrame leafVal twoWorldRoot (fun v hv => by
      have hv1 : v = twoWorldOther := hv.2
      subst hv1
      exact fun _ => rfl)
  revert hroot
  decide

/-- **Consistency**: the false constant is not derivable. -/
theorem der_fal_not : ¬ Der (ModalForm.fal) := by
  refine Der.not_of_countermodel (F := twoWorldFrame) (val := leafVal) (w := twoWorldRoot) ?_
  exact fun h => h

#print axioms payor_fair_to_cooperateBot
#print axioms payor_mutual_cooperation
#print axioms PayorDuel.rowCooperates
#print axioms payor_mutual_cooperation_symm
#print axioms payor_mutual_needs_opponent
#print axioms twoWorldFrame_trans
#print axioms twoWorldFrame_converse_wf
#print axioms payor_bare_form_not_valid
#print axioms payorLemma
#print axioms Prov.box
#print axioms Prov.prod
#print axioms payor_cooperation
#print axioms payor_self_cooperation
#print axioms Der.sound
#print axioms payor_hypothesis_not_derivable
#print axioms der_fal_not

end ProgramGames_en
