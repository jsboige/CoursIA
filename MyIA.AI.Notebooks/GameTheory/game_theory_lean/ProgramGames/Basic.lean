import Mathlib.Tactic
import RepeatedGames.Stage

/-!
# Jeux-programmes bornés dans le Dilemme du prisonnier

Ce module formalise le noyau fini de la tranche L1 de #15062. Un agent porte un
code public et une borne de raisonnement. Son interprète est une fonction totale :
un budget nul produit immédiatement une action, et aucun résultat ne dépend d'une
recherche de preuve non bornée.

La construction s'inspire des jeux-programmes de Barasz et al. (2014) et des
agents bornés de Critch (2016), sans formaliser ici la logique de prouvabilité ni
le théorème de Löb. Elle fournit le socle calculable auquel le notebook Python
peut confronter ses tables de tournoi.
-/

namespace ProgramGames

open RepeatedGames RepeatedGames.PDAction

/-- Code public d'un agent-programme dans le modèle fini. `mirror` inspecte le
code adverse, mais sa décision reste bornée et terminante. -/
inductive ProgramCode where
  | cooperateBot
  | defectBot
  | mirror
  deriving DecidableEq, Repr

/-- Un agent-programme associe un code public à un budget de raisonnement fini. -/
structure ProgramAgent where
  code : ProgramCode
  budget : Nat
  deriving DecidableEq, Repr

/-- Interprète total des codes publics. À budget nul, `mirror` dévie ; avec un
budget positif, il coopère sauf contre le code explicitement défecteur. -/
def act (agent : ProgramAgent) (opponent : ProgramCode) : PDAction :=
  match agent.code with
  | .cooperateBot => cooperate
  | .defectBot => defect
  | .mirror =>
      match agent.budget with
      | 0 => defect
      | _ + 1 => if opponent = .defectBot then defect else cooperate

/-- Résultat ordonné d'une confrontation : action du joueur ligne, puis colonne. -/
def outcome (row column : ProgramAgent) : PDAction × PDAction :=
  (act row column.code, act column row.code)

/-- Un agent est inexploitable sur une famille finie s'il ne coopère jamais
pendant que son adversaire dévie. -/
def Unexploitable (agent : ProgramAgent) (opponents : List ProgramAgent) : Prop :=
  ∀ opponent ∈ opponents, outcome agent opponent ≠ (cooperate, defect)

/-- Deux agents coopèrent mutuellement pour leurs codes et budgets publics. -/
def MutualCooperation (left right : ProgramAgent) : Prop :=
  outcome left right = (cooperate, cooperate)

/-- Un profil est un équilibre de programmes relativement à une famille finie
si aucune substitution unilatérale dans cette famille n'améliore strictement le
paiement de stage du joueur concerné. -/
def ProgramNash (game : PrisonersDilemma) (universe : List ProgramAgent)
    (left right : ProgramAgent) : Prop :=
  (∀ alternative ∈ universe,
    stagePayoff game (outcome alternative right).1 (outcome alternative right).2 ≤
      stagePayoff game (outcome left right).1 (outcome left right).2) ∧
  (∀ alternative ∈ universe,
    stagePayoff game (outcome left alternative).2 (outcome left alternative).1 ≤
      stagePayoff game (outcome left right).2 (outcome left right).1)

/-- Organe calculable de coopération mutuelle. -/
def mutualCooperationCheck (left right : ProgramAgent) : Bool :=
  decide (MutualCooperation left right)

/-- Organe calculable d'inexploitabilité sur une famille finie. -/
def unexploitableCheck (agent : ProgramAgent)
    (opponents : List ProgramAgent) : Bool :=
  opponents.all fun opponent => decide (outcome agent opponent ≠ (cooperate, defect))

/-- Organe calculable d'équilibre relatif sur une famille finie. -/
def programNashCheck (game : PrisonersDilemma) (universe : List ProgramAgent)
    (left right : ProgramAgent) : Bool :=
  (universe.all fun alternative => decide (
    stagePayoff game (outcome alternative right).1 (outcome alternative right).2 ≤
      stagePayoff game (outcome left right).1 (outcome left right).2)) &&
  (universe.all fun alternative => decide (
    stagePayoff game (outcome left alternative).2 (outcome left alternative).1 ≤
      stagePayoff game (outcome left right).2 (outcome left right).1))

/-- L'organe booléen est correct et complet pour la propriété propositionnelle. -/
theorem programNashCheck_eq_true (game : PrisonersDilemma)
    (universe : List ProgramAgent) (left right : ProgramAgent) :
    programNashCheck game universe left right = true ↔
      ProgramNash game universe left right := by
  simp [programNashCheck, ProgramNash]

/-- Bot qui coopère sans inspection. -/
def cooperateBot : ProgramAgent := ⟨.cooperateBot, 0⟩

/-- Bot qui dévie sans inspection. -/
def defectBot : ProgramAgent := ⟨.defectBot, 0⟩

/-- Bot miroir doté d'un budget strictement positif. -/
def mirrorBot : ProgramAgent := ⟨.mirror, 1⟩

/-- Famille témoin finie utilisée par les certificats calculables. -/
def basicFamily : List ProgramAgent := [cooperateBot, defectBot, mirrorBot]

/-- Paramétrage canonique `T=5, R=3, P=1, S=0` du Dilemme du prisonnier. -/
def canonicalPD : PrisonersDilemma where
  T := 5
  R := 3
  P := 1
  S := 0
  hTR := by norm_num
  hRP := by norm_num
  hPS := by norm_num
  hPD := by norm_num

/-- Deux bots coopérateurs produisent la coopération mutuelle. -/
theorem cooperate_cooperate : MutualCooperation cooperateBot cooperateBot := by
  rfl

/-- Deux bots défecteurs produisent la défection mutuelle. -/
theorem defect_defect : outcome defectBot defectBot = (defect, defect) := by
  rfl

/-- Le bot miroir coopère avec lui-même lorsque son budget est positif. -/
theorem mirror_mirror : MutualCooperation mirrorBot mirrorBot := by
  rfl

/-- Le bot défecteur est inexploitable contre toute famille : sa propre action
n'est jamais `cooperate`. -/
theorem defectBot_unexploitable (opponents : List ProgramAgent) :
    Unexploitable defectBot opponents := by
  intro opponent hopponent
  simp [outcome, act, defectBot]

/-- Le vérificateur fini confirme l'inexploitabilité du bot miroir dans la
famille témoin : il dévie contre `defectBot` et coopère avec les autres. -/
theorem mirror_basicFamily_unexploitable :
    unexploitableCheck mirrorBot basicFamily = true := by
  decide

/-- Dans le PD canonique et la famille témoin, la défection mutuelle est un
équilibre de programmes relatif : toute déviation unilatérale contre le bot
défecteur rapporte au plus `P`. -/
theorem defect_profile_programNash :
    ProgramNash canonicalPD basicFamily defectBot defectBot := by
  norm_num [ProgramNash, basicFamily, canonicalPD, cooperateBot, defectBot,
    mirrorBot, outcome, act, stagePayoff]

/-- Le même certificat est exposé par l'organe booléen destiné au notebook. -/
theorem defect_profile_check :
    programNashCheck canonicalPD basicFamily defectBot defectBot = true := by
  decide

end ProgramGames
