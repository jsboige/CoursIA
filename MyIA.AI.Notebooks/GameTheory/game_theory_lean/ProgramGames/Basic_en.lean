import Mathlib.Tactic
import RepeatedGames.Stage_en

/-!
# Bounded program games in the Prisoner's Dilemma

This module formalises the finite kernel of tranche L1 from #15062. An agent
carries public code and a reasoning bound. Its interpreter is total: a zero
budget immediately produces an action, and no result depends on an unbounded
proof search.

The construction is inspired by the program games of Barasz et al. (2014) and
the bounded agents of Critch (2016), without formalising provability logic or
Löb's theorem here. It provides the computable foundation against which the
Python notebook can check its tournament tables.
-/

namespace ProgramGames_en

open RepeatedGames_en RepeatedGames_en.PDAction

/-- Public code of a program agent in the finite model. `mirror` inspects the
opponent's code, but its decision remains bounded and terminating. -/
inductive ProgramCode where
  | cooperateBot
  | defectBot
  | mirror
  deriving DecidableEq, Repr

/-- A program agent associates public code with a finite reasoning budget. -/
structure ProgramAgent where
  code : ProgramCode
  budget : Nat
  deriving DecidableEq, Repr

/-- Total interpreter of public codes. At budget zero, `mirror` defects; with a
positive budget, it cooperates except against explicitly defecting code. -/
def act (agent : ProgramAgent) (opponent : ProgramCode) : PDAction :=
  match agent.code with
  | .cooperateBot => cooperate
  | .defectBot => defect
  | .mirror =>
      match agent.budget with
      | 0 => defect
      | _ + 1 => if opponent = .defectBot then defect else cooperate

/-- Ordered confrontation outcome: row player's action, then column player's. -/
def outcome (row column : ProgramAgent) : PDAction × PDAction :=
  (act row column.code, act column row.code)

/-- An agent is unexploitable on a finite family if it never cooperates while
its opponent defects. -/
def Unexploitable (agent : ProgramAgent) (opponents : List ProgramAgent) : Prop :=
  ∀ opponent ∈ opponents, outcome agent opponent ≠ (cooperate, defect)

/-- Two agents mutually cooperate for their public codes and budgets. -/
def MutualCooperation (left right : ProgramAgent) : Prop :=
  outcome left right = (cooperate, cooperate)

/-- A profile is a program equilibrium relative to a finite family when no
unilateral substitution in that family strictly improves the relevant player's
stage payoff. -/
def ProgramNash (game : PrisonersDilemma) (universe : List ProgramAgent)
    (left right : ProgramAgent) : Prop :=
  (∀ alternative ∈ universe,
    stagePayoff game (outcome alternative right).1 (outcome alternative right).2 ≤
      stagePayoff game (outcome left right).1 (outcome left right).2) ∧
  (∀ alternative ∈ universe,
    stagePayoff game (outcome left alternative).2 (outcome left alternative).1 ≤
      stagePayoff game (outcome left right).2 (outcome left right).1)

/-- Computable mutual-cooperation checker. -/
def mutualCooperationCheck (left right : ProgramAgent) : Bool :=
  decide (MutualCooperation left right)

/-- Computable unexploitable checker on a finite family. -/
def unexploitableCheck (agent : ProgramAgent)
    (opponents : List ProgramAgent) : Bool :=
  opponents.all fun opponent => decide (outcome agent opponent ≠ (cooperate, defect))

/-- Computable relative-equilibrium checker on a finite family. -/
def programNashCheck (game : PrisonersDilemma) (universe : List ProgramAgent)
    (left right : ProgramAgent) : Bool :=
  (universe.all fun alternative => decide (
    stagePayoff game (outcome alternative right).1 (outcome alternative right).2 ≤
      stagePayoff game (outcome left right).1 (outcome left right).2)) &&
  (universe.all fun alternative => decide (
    stagePayoff game (outcome left alternative).2 (outcome left alternative).1 ≤
      stagePayoff game (outcome left right).2 (outcome left right).1))

/-- The Boolean checker is sound and complete for the propositional property. -/
theorem programNashCheck_eq_true (game : PrisonersDilemma)
    (universe : List ProgramAgent) (left right : ProgramAgent) :
    programNashCheck game universe left right = true ↔
      ProgramNash game universe left right := by
  simp [programNashCheck, ProgramNash]

/-- Bot that cooperates without inspection. -/
def cooperateBot : ProgramAgent := ⟨.cooperateBot, 0⟩

/-- Bot that defects without inspection. -/
def defectBot : ProgramAgent := ⟨.defectBot, 0⟩

/-- Mirror bot with a strictly positive budget. -/
def mirrorBot : ProgramAgent := ⟨.mirror, 1⟩

/-- Finite witness family used by the computable certificates. -/
def basicFamily : List ProgramAgent := [cooperateBot, defectBot, mirrorBot]

/-- Canonical `T=5, R=3, P=1, S=0` Prisoner's Dilemma parameters. -/
def canonicalPD : PrisonersDilemma where
  T := 5
  R := 3
  P := 1
  S := 0
  hTR := by norm_num
  hRP := by norm_num
  hPS := by norm_num
  hPD := by norm_num

/-- Two cooperating bots produce mutual cooperation. -/
theorem cooperate_cooperate : MutualCooperation cooperateBot cooperateBot := by
  rfl

/-- Two defecting bots produce mutual defection. -/
theorem defect_defect : outcome defectBot defectBot = (defect, defect) := by
  rfl

/-- The mirror bot cooperates with itself when its budget is positive. -/
theorem mirror_mirror : MutualCooperation mirrorBot mirrorBot := by
  rfl

/-- The defecting bot is unexploitable against every family: its own action is
never `cooperate`. -/
theorem defectBot_unexploitable (opponents : List ProgramAgent) :
    Unexploitable defectBot opponents := by
  intro opponent hopponent
  simp [outcome, act, defectBot]

/-- The finite checker confirms that the mirror bot is unexploitable in the
witness family: it defects against `defectBot` and cooperates otherwise. -/
theorem mirror_basicFamily_unexploitable :
    unexploitableCheck mirrorBot basicFamily = true := by
  decide

/-- In the canonical PD and witness family, mutual defection is a relative
program equilibrium: every unilateral deviation against the defecting bot pays
at most `P`. -/
theorem defect_profile_programNash :
    ProgramNash canonicalPD basicFamily defectBot defectBot := by
  norm_num [ProgramNash, basicFamily, canonicalPD, cooperateBot, defectBot,
    mirrorBot, outcome, act, stagePayoff]

/-- The Boolean checker exposes the same certificate to the notebook. -/
theorem defect_profile_check :
    programNashCheck canonicalPD basicFamily defectBot defectBot = true := by
  decide

end ProgramGames_en
