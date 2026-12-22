import NF185Exact

/-!
# Temoin consommateur du paquet amont NF185

Ce module importe `NF185Exact`, le module du theoreme
`NFMachine185.halts_iff_nf_refutation`, et le reexporte sous un nom du
consommateur. Sans les sources epinglees, cet import est fatal : le build
ne peut pas etre vert a vide (mesure sur Lake 5.0.0 / Lean 4.35.0 : un
module declare sans source ne rend `lake build` rouge qu'a l'import).

Le theoreme amont, tel que l'ecrit `NF185Exact.lean` :

    TM.Halts CS185.Table.machine CS185.Table.start ↔ (𝗡𝗙 ⊢ ⊥)

une machine de Turing a 185 etats construite par l'amont s'arrete sur son
etat initial **si et seulement si NF (New Foundations) derive une
contradiction**. La portee NF n'est pas celle du lac voisin
`busybeaver_lean`, qui traite de PA (Peano) via PA196 : les deux
calibrages ne se reduisent pas l'un a l'autre.

## Garde d'axiomes

La sortie `#print axioms` du témoin est **figee** par un `#guard_msgs` :
l'ensemble attendu est celui mesure sur le build du pin amont (trois
axiomes classiques, onze ancres `native_decide`), et toute derive --
axiome supplementaire, `sorryAx` -- fait echouer la compilation, sans
attendre la CI. C'est la contrepartie locale de l'audit amont, dont les
`#print axioms` ne sont pas gardes.

La garde passe sans rien imprimer : `#guard_msgs` consomme le message
qu'elle compare. Le verdict du temoin est donc imprime une seconde fois,
hors garde, juste apres -- c'est cette copie que lit l'audit d'un journal
de build (`scripts/lean/audit_nf185_axioms.py --build-log`), qui exige
d'y trouver les deux declarations epinglees.

La porte CI rejoue la meme mesure : `axiom_check_step.py` n'interroge
aucun journal, il **execute** `lake env lean --stdin` sur un `import`
suivi des commandes `#print axioms` epinglees par le manifeste
(`axiom-declarations`), et confronte les noms a
`scripts/lean/allow_axioms_nf185.txt`.
-/

namespace NfBb185

-- Les memes `open` que `NF185Exact.lean`, pour reecrire l'enonce dans les
-- memes notations (`TM`, `NF` math gras, `|-`). Mesure sur les sources de
-- Lean 4.35.0 : `open` est une commande (Parser/Command.lean:898) ; la forme
-- `open ... in` n'existe que pour les TERMES et les TACTIQUES (:1065, :1080),
-- jamais en prefixe d'une declaration. Le scope est ici le namespace NfBb185.
open NF210 FFL FFL.FirstOrder

/-- Reexport du theoreme amont sous le nom du consommateur. Corps
constant : la preuve reste celle de `NFMachine185`. L'enonce est reecrit
ici, dans les memes notations que chez l'amont : il est donc verifie par
unification contre celui de `NF185Exact.lean`, pas recopie sans controle. -/
theorem witness_halts_iff_nf_refutation :
    TM.Halts CS185.Table.machine CS185.Table.start ↔ (𝗡𝗙 ⊢ ⊥) :=
  NFMachine185.halts_iff_nf_refutation

end NfBb185

#print axioms NFMachine185.halts_iff_nf_refutation

/--
info: 'NfBb185.witness_halts_iff_nf_refutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 P185.Phase.all_checked._native.native_decide.ax_1_1✝,
 P185.ArithmeticReturn.all_checked._native.native_decide.ax_1_1✝,
 P185.FiniteCarry.all_finite_carries._native.native_decide.ax_1_1✝,
 P185.CanonicalControl.checked._native.native_decide.ax_1_1✝,
 P185.CanonicalControl.positive_prefixes._native.native_decide.ax_1_1✝,
 P185.Control.cases_verified._native.native_decide.ax_1_1✝,
 P185.Control.coverage._native.native_decide.ax_1_1✝,
 P185.Source.complete_ordered_prefix_code._native.native_decide.ax_1_1✝,
 P185.Source.unique_conditional_halt._native.native_decide.ax_1_1✝,
 P185.Frame.all_targets._native.native_decide.ax_1_1✝,
 P185.Source.agreement._native.native_decide.ax_1_1✝]
-/
#guard_msgs in
#print axioms NfBb185.witness_halts_iff_nf_refutation

-- Copie visible du verdict garde ci-dessus, pour le journal du build.
#print axioms NfBb185.witness_halts_iff_nf_refutation
