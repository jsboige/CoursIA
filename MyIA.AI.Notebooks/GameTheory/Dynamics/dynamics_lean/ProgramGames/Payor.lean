/-
Lemme de Payor — énoncé, preuve et coopération payorienne
=========================================================

Deux sources, lues dans leurs copies archivées, et un vocabulaire à
distinguer.

## Sources

1. Andrew Critch, « Modal Fixpoint Cooperation without Löb's Theorem »,
   Alignment Forum, 2023-02-05 (billet `2WpPRrqrFQa6n2x3W`). Il énonce
   le **lemme de Payor**, le prouve en six lignes, et en déduit la
   coopération d'un groupe de trois agents. C'est la source de la partie
   syntaxique de ce module.
2. transhumanist_atom_understander, « Payorian cooperation is easy with
   Kripke frames », Alignment Forum, 2026-03-09. Il prouve
   **sémantiquement**, sur un cadre de Kripke, que deux FairBots
   payoriens coopèrent. C'est la source de la partie sémantique.

Issue #29739, fille de #26985.

## Lemme et clause : deux énoncés que le carnet `Dynamics-04c` confondait

Le **lemme** est une règle à une variable : « Lemma: If ⊢□(□x →x) →x
then ⊢x » (source 1). Sa preuve n'utilise que « necessitation and
distributivity », c'est-à-dire ce que ce module appelle la nécessitation
d'un système de preuve (`Prov.nec`) et sa distribution (`Prov.dist`) :
ni axiome 4, ni point fixe, ni théorème de Löb. C'est `payorLemma`.

La **clause du FairBot payorien** est une définition de bot, à deux
variables : `P ↔ □(□P → Q)` (source 2), où `P` lit « le FairBot
coopère » et `Q` « son adversaire coopère ». L'énoncé nu
`□(□A → B) → A` est cette clause privée de sa réciproque. Ce n'est pas
un théorème, et ce module le mesure deux fois : `payor_bare_form_not_valid`
en donne un contre-modèle de Kripke, et `payor_hypothesis_not_derivable`
montre que l'hypothèse du lemme — dont l'énoncé nu est l'instance
`B := A` — n'est pas dérivable dans `Der`. Quand l'adversaire est le
FairBot lui-même, la clause devient `P ↔ □(□P → P)` : sa réciproque est
l'hypothèse du lemme, qui conclut `⊢ P`. C'est `payor_self_cooperation`,
et la source 2 en donne la preuve sémantique que ce module instrumente
plus bas.

## Trois constats mesurés sur la partie sémantique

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

## Ce que la partie syntaxique ajoute

`payorLemma`, `Prov.box`, `Prov.prod`, `payor_cooperation`,
`payor_self_cooperation` et `Der.sound` ne dépendent d'aucun axiome
(`#print axioms`). Les deux contre-modèles `payor_hypothesis_not_derivable`
et `der_fal_not` dépendent de `propext` seul, au même niveau que le
témoin sémantique existant. Aucun `sorry`.

## Pourquoi une relation `Der` minimale, et non l'interface `ModalProvability`

`ProgramGames.FairBot` mesure (T4, #26945) que son interface dégénère
dès qu'elle porte le schéma de Löb : toute instance boote toute
proposition (`every_instance_boxes_everything`). Un énoncé du lemme dans
cette interface y serait vrai de vacuité et n'apprendrait rien. Le lemme
est donc énoncé sur `Der`, où il n'est pas vide : son hypothèse n'y est
pas dérivable (`payor_hypothesis_not_derivable`). La partie sémantique,
elle, est la sémantique de la source 2 : des mondes, une relation de
visibilité, des propositions lues comme prédicats de mondes. La
correspondance avec la prouvabilité réelle (les cadres transitifs
converse bien fondés de la logique GL) reste citée, pas prouvée ici. Le
cadre témoin, lui, est montré GL : `twoWorldFrame_trans` et
`twoWorldFrame_converse_wf`.

## Lecture des énoncés

`knec F p w` se lit « `p` est vrai en tout monde visible de `w` ». La
structure `PayorDuel` rassemble les prémisses de la source 2 à la racine
`w` : la clause du FairBot (`row`) et, sous une nécessité, la clause de
son adversaire (`col`). `Der φ` se lit « `φ` est dérivable » dans le
système minimal K (tautologies, modus ponens, axiome K, nécessitation) ;
`Prov` est un système de preuve vu par ses seules forces de
nécessitation et de distribution. Aucun axiome, aucun `sorry`.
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

/-! ## Le lemme de Payor : syntaxe

Copie pédagogique déclarée, motif : la logique modale de la prouvabilité
existe déjà dans le lake voisin `formal_logic_lean` (systèmes de Hilbert
de `FormalLogic.ModalZoo`, schéma de Löb de `FormalLogic.GLBridge`, preuve
de Löb de `FormalLogic.FairBotLoeb`). Ce lake ne peut pas l'importer : deux
lakes ne s'importent pas, et les toolchains diffèrent (4.33.0 ici, 4.33.1
là). La relation `Der` ci-dessous redéfinit donc, réduit au minimum exigé
par le lemme, ce que `ModalZoo` appelle un système de Hilbert K — un
schéma de tautologies, l'axiome K, le modus ponens et la nécessitation.
Le schéma de Löb (`FormalLogic.GLBridge.loeb_schema`) est cité, jamais
repris : le lemme de Payor n'en a pas besoin. -/

/-- Formule modale : atome numéroté, constante vraie ou fausse,
implication, conjonction, boîte. -/
inductive ModalForm : Type where
  | atom : Nat → ModalForm
  | ver : ModalForm
  | fal : ModalForm
  | imp : ModalForm → ModalForm → ModalForm
  | conj : ModalForm → ModalForm → ModalForm
  | box : ModalForm → ModalForm

/- Notations locales à ce module : `⟶` est l'implication matérielle des
formules, `□` la boîte d'un système de preuve, `∧` la conjonction des
formules modales (elle coexiste avec `And` de `Prop`, la résolution de
surcharge tranche par le type). -/
infixr:65 " ⟶ " => ModalForm.imp
prefix:100 "□" => ModalForm.box
infixr:68 " ∧ " => ModalForm.conj

/-- Valeur propositionnelle d'une formule sous une valuation `v` de ses
feuilles : un atome et une sous-formule sous une boîte sont lus dans `v`,
le reste est calculé. -/
def veval (v : ModalForm → Prop) : ModalForm → Prop
  | ModalForm.atom a => v (ModalForm.atom a)
  | ModalForm.box a => v (ModalForm.box a)
  | ModalForm.ver => True
  | ModalForm.fal => False
  | ModalForm.imp a b => veval v a → veval v b
  | ModalForm.conj a b => veval v a ∧ veval v b

/-- Une tautologie : vraie sous toute valuation de ses feuilles. -/
@[reducible] def Taut (φ : ModalForm) : Prop := ∀ v : ModalForm → Prop, veval v φ

/-- Dérivabilité dans le système minimal K : schéma de tautologies,
modus ponens, axiome K, nécessitation. Aucune autre règle. -/
inductive Der : ModalForm → Prop where
  /-- Toute tautologie propositionnelle est dérivable. -/
  | taut {φ : ModalForm} (h : Taut φ) : Der φ
  /-- Modus ponens. -/
  | mp {φ ψ : ModalForm} (h₁ : Der (φ ⟶ ψ)) (h₂ : Der φ) : Der ψ
  /-- L'axiome K : la boîte distribue l'implication. -/
  | k {φ ψ : ModalForm} : Der (□(φ ⟶ ψ) ⟶ (□φ ⟶ □ψ))
  /-- Nécessitation : si `⊢ φ` alors `⊢ □φ`. -/
  | nec {φ : ModalForm} (h : Der φ) : Der (□φ)

/-- Le syllogisme : une tautologie propositionnelle, donc dérivable sans
faire appel à la boîte. -/
theorem Der.trans {a b c : ModalForm} (h₁ : Der (a ⟶ b)) (h₂ : Der (b ⟶ c)) :
    Der (a ⟶ c) := by
  have t : Der ((b ⟶ c) ⟶ ((a ⟶ b) ⟶ (a ⟶ c))) :=
    Der.taut (fun _ hbc hab ha => hbc (hab ha))
  exact Der.mp (Der.mp t h₂) h₁

/-- Un système de preuve `□` tel que le lemme de Payor le demande : une
traduction des formules, la nécessitation et la distribution de K. Rien
d'autre n'est exigé — ni axiome 4, ni schéma de Löb, ni point fixe. -/
structure Prov where
  /-- La traduction d'une formule par la boîte du système. -/
  ap : ModalForm → ModalForm
  /-- Nécessitation : `⊢ φ` donne `⊢ □φ`. -/
  nec : ∀ {x : ModalForm}, Der x → Der (ap x)
  /-- Distribution : `⊢ □(φ → ψ) → (□φ → □ψ)`. -/
  dist : ∀ {x y : ModalForm}, Der (ap (x ⟶ y) ⟶ (ap x ⟶ ap y))

/-- **Lemme de Payor** (source 1) : si `⊢ □(□x → x) → x` alors `⊢ x`.
La preuve suit les lignes de la source : `x → (□x → x)` par tautologie
(`A → (B → A)`) ; `□x → □(□x → x)` par nécessitation et distribution ;
`□x → x` par modus ponens avec l'hypothèse ; `□(□x → x)` par
nécessitation ; `x` par modus ponens. Ni axiome 4, ni point fixe, ni
Löb. -/
theorem payorLemma (m : Prov) {x : ModalForm} (h : Der (m.ap (m.ap x ⟶ x) ⟶ x)) :
    Der x := by
  have h1 : Der (x ⟶ (m.ap x ⟶ x)) := Der.taut (fun _ hx _ => hx)
  have h2 : Der (m.ap x ⟶ m.ap (m.ap x ⟶ x)) := Der.mp m.dist (m.nec h1)
  have h4 : Der (m.ap x ⟶ x) := Der.trans h2 h
  have h5 : Der (m.ap (m.ap x ⟶ x)) := m.nec h4
  exact Der.mp h h5

/-- La boîte syntaxique est un système de preuve au sens de `Prov`. -/
def Prov.box : Prov where
  ap φ := ModalForm.box φ
  nec := Der.nec
  dist := Der.k

/-- Produit de deux systèmes de preuve : `□₁₂x` est la conjonction de
`□₁x` et de `□₂x`. Il vérifie encore nécessitation et distribution —
c'est ce qui autorise à lire `□_E` de la source 1 comme un système de
preuve à part entière. -/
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

/-- L'énoncé « tout le monde coopère », `E = A ∧ B ∧ C` de la source 1,
associé à droite. -/
def tripleAct (A B C : ModalForm) : ModalForm := A ∧ (B ∧ C)

/-- La lecture de `□_E` par trois systèmes de preuve : `□_A x ∧ (□_B x ∧
□_C x)`. Définitionnellement `(Prov.prod mA (Prov.prod mB mC)).ap`. -/
def tripleBox (mA mB mC : Prov) (φ : ModalForm) : ModalForm :=
  mA.ap φ ∧ (mB.ap φ ∧ mC.ap φ)

/-- Étape 4 et 5 de la source 1 : de `⊢ □_i Ψ → X_i` pour les trois
agents, on tire `⊢ □_E Ψ → A ∧ B ∧ C` — la combinaison par `∧`, puis la
lecture par la définition de `E` et de `□_E`. -/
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

/-- **Théorème de la source 1** : trois agents dont chacun satisfait
`⊢ □_i(□_E E → E) → X_i` coopèrent tous les trois, `⊢ E`. La preuve est
celle de la source : `prov_conj_hyp` (ses étapes 4 et 5) donne
`⊢ □_E(□_E E → E) → E`, puis `payorLemma` (son étape 6) conclut, avec
`□_E` lu comme le produit `Prov.prod`. La source suppose les trois
systèmes extensions de l'arithmétique de Peano ; la preuve n'utilise que
nécessitation et distribution, et ce module ne demande que cela. -/
theorem payor_cooperation (mA mB mC : Prov) (A B C : ModalForm)
    (hA : Der (mA.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ A))
    (hB : Der (mB.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ B))
    (hC : Der (mC.ap (tripleBox mA mB mC (tripleAct A B C) ⟶ tripleAct A B C) ⟶ C)) :
    Der (tripleAct A B C) :=
  payorLemma (m := Prov.prod mA (Prov.prod mB mC))
    (prov_conj_hyp mA mB mC _ A B C hA hB hC)

/-- Le cas diagonal de la source 2, en syntaxe : si la clause du FairBot
payorien est un théorème dans les deux sens (`x → □(□x → x)` et
`□(□x → x) → x`), le bot coopère, `⊢ x`. La réciproque de la clause est
l'hypothèse du lemme, appliquée au système de preuve syntaxique. -/
theorem payor_self_cooperation {x : ModalForm}
    (h : Der (x ⟶ □(□x ⟶ x)) ∧ Der (□(□x ⟶ x) ⟶ x)) : Der x :=
  payorLemma Prov.box h.2

/-! ## Solidité : ce que `Der` établit vaut sur tout cadre -/

/-- Sémantique de Kripke des formules modales : `denote F val φ w` lit `φ`
au monde `w` du cadre `F`, sous la valuation `val` des atomes ; la boîte
est la nécessité `knec`. -/
def denote (F : KripkeFrame) (val : F.World → Nat → Bool) :
    ModalForm → F.World → Prop
  | ModalForm.atom a, w => val w a = true
  | ModalForm.ver, _ => True
  | ModalForm.fal, _ => False
  | ModalForm.imp a b, w => denote F val a w → denote F val b w
  | ModalForm.conj a b, w => denote F val a w ∧ denote F val b w
  | ModalForm.box a, w => knec (fun v => denote F val a v) w

/-- Au monde `w`, la lecture sémantique d'une formule est sa valeur
propositionnelle sous la valuation qui envoie chaque feuille sur sa
propre lecture en `w`. C'est le pont entre `Taut` et la sémantique. -/
theorem denote_eq_veval (F : KripkeFrame) (val : F.World → Nat → Bool) (w : F.World) :
    ∀ φ : ModalForm, denote F val φ w ↔ veval (fun ψ => denote F val ψ w) φ
  | ModalForm.atom _ => .rfl
  | ModalForm.ver => .rfl
  | ModalForm.fal => .rfl
  | ModalForm.imp a b => imp_congr (denote_eq_veval F val w a) (denote_eq_veval F val w b)
  | ModalForm.conj a b => and_congr (denote_eq_veval F val w a) (denote_eq_veval F val w b)
  | ModalForm.box _ => .rfl

/-- **Solidité** : toute formule dérivable dans `Der` est vraie en tout
monde de tout cadre de Kripke, pour toute valuation des atomes. Preuve
constructive par induction sur la dérivation, aucun axiome. La boîte y
est lue comme nécessité, sans aucune hypothèse sur la relation de
visibilité. -/
theorem Der.sound {φ : ModalForm} (d : Der φ) :
    ∀ (F : KripkeFrame) (val : F.World → Nat → Bool) (w : F.World), denote F val φ w := by
  induction d with
  | taut h => exact fun F val w => (denote_eq_veval F val w _).2 (h _)
  | mp _ _ ih₁ ih₂ => exact fun F val w => ih₁ F val w (ih₂ F val w)
  | k => exact fun F val w hkd hk => knec_imp hkd hk
  | nec _ ih => exact fun F val w v hv => ih F val v

/-- Un contre-modèle réfute la dérivabilité. -/
theorem Der.not_of_countermodel {F : KripkeFrame} {val : F.World → Nat → Bool}
    {w : F.World} {φ : ModalForm} (h : ¬ denote F val φ w) : ¬ Der φ :=
  fun d => h (d.sound F val w)

/-- Décidabilité de l'égalité sur les mondes du cadre témoin. La
résolution d'instances ne voit pas à travers le `def` `twoWorldFrame`, il
faut l'instance locale. -/
local instance : DecidableEq twoWorldFrame.World := fun a b => instDecidableEqFin 2 a b

/-- Valuation témoin sur le cadre à deux mondes : l'atome y est vrai en
l'autre monde seulement. -/
def leafVal : twoWorldFrame.World → Nat → Bool := fun w _ => decide (w = twoWorldOther)

/-- **L'hypothèse du lemme n'est pas un théorème.** Pour `x` l'atome `0`,
`□(□x → x) → x` n'est pas dérivable : sur le cadre témoin, `□(□x → x)`
est vraie à la racine et `x` y est fausse. Le lemme ne transforme donc
pas une vérité vide en conclusion ; il transforme une hypothèse propre au
bot en conclusion. C'est aussi l'instance `B := A` de la forme nue
`□(□A → B) → A`, non dérivable elle non plus. -/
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

/-- **Cohérence** : la constante fausse n'est pas dérivable. -/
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

end ProgramGames
