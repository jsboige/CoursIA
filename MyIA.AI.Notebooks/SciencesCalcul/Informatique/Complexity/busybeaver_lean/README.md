# busybeaver_lean — consommateur epingle de PA196

Lake Lean 4 qui consomme, **sans fork ni adaptation**, le paquet `PA196` du
depot [jamesyc/BusyBeaver](https://github.com/jamesyc/BusyBeaver) : une machine
de Turing de 196 etats de travail dont l'arret est independant de l'arithmetique
de Peano.

| Element | Valeur |
| --- | --- |
| Depot amont | `https://github.com/jamesyc/BusyBeaver.git` |
| Commit epingle | `8419afeb6513c2ec5a14d4cbd0d2ade43d5553b0` |
| Sous-repertoire charge | `PA196/` (syntaxe Lake `from git ... / "PA196"`) |
| Toolchain | `leanprover/lean4:v4.35.0` (celui du paquet amont) |
| Licence amont | MIT |

## Ce que PA196 etablit

La machine `M` n'est pas une tentative de record de la fonction du castor
affaire : c'est un **chercheur de refutation**. Sa bande encode un programme de
registres qui enumere les mots d'une derivation dans PA ; elle s'arrete en lisant
le code de la contradiction (`M(0,0)`).

Soit `H` son enonce d'arret arithmetique, construit sur les lignes de sa table
par la formule de trace. Le papier etablit (Theoreme 1.1) : si PA est coherente,
`M` ne s'arrete pas depuis une bande blanche et `PA ⊬ ¬H` ; si PA est correcte
pour le modele standard, `PA ⊬ H` aussi. L'enonce d'arret est donc **independant**
de PA, et `¬H` est vrai dans `ℕ`.

Le pont tient en deux implications demontrees dans PA (preuve du theoreme) :

    PA ⊢ (Prov_PA(⌜⊥⌝) → H)        PA ⊢ (¬H → Con(PA))

La premiere transporte une refutation codee vers une trace d'arret, y compris
quand le code de preuve et la longueur de trace sont non standard ; la seconde
en est la contraposable. Le second theoreme d'incompletude de Godel — une theorie
coherente, assez forte pour l'arithmetique, ne prouve pas sa propre coherence —
exclut alors `PA ⊢ ¬H`. L'autre cote demande une hypothese plus forte, la
correction : `¬H` est vrai dans `ℕ`, donc seule une theorie correcte est assuree
de ne pas prouver `H`.

En modeles : `¬H` est `Π₁` ; `PA ⊬ ¬H` et la coherence de PA donnent, par
completude, un modele de PA ou `H` est vrai — un modele non standard, ou la
machine s'arrete apres un nombre non standard de pas. L'independance est relative
a la theorie : elle ne donne ni valeur de `BB`, ni borne sur le nombre d'etats
necessaires.

## Pourquoi un lake separe

`formal_logic_lean`, le lake voisin, est en Lean 4.33.1 : c'est la version de son
manifeste Mathlib et de son fork ModalLogic. PA196 est en 4.35.0, et son
`vendor/Foundation` l'est aussi. Le corpus amont est volumineux ; le
ramener a 4.33.1 pour le seul besoin du lake voisin demanderait de porter tout le
corpus, alors qu'un lake par toolchain est la forme prevue par Lake. Les deux
lakes vivent donc cote a cote, chacun avec sa version : le consommateur epingle
ne depend d'aucune adaptation.

## Cablage CI et temoins

Ce lake a une entree dans `scripts/lean/ci_lakes.json` (`sorry-baseline: 0`,
`axiom-target-modules: "*"`, `axiom-fail-on-sorry: true`), et ses chemins sont
dans l'union de declenchement de `.github/workflows/lean-ci-matrix.yml` : la porte
d'axiomes y enumere les declarations des **sources propres** du lake. C'est ce qui
donne un sens aux quatre temoins `def witness_*` a corps constant : sans
declaration propre, le module serait traite comme propre par vacuite (rien a
enumerer, rien d'audite) — et puisque le corps d'un temoin est la constante
amont, ce sont les axiomes de l'amont que la porte verifie. La construction et
l'audit sont joues par le carnet (`lake build` sous l'organe borne `lean_exec.py`,
audit d'axiomes). Doctrine nommee dans
[`lean-lakes-doctrine.md`](../../../../../docs/reference/lean-lakes-doctrine.md)
R2 : « les exceptions sont nommees, jamais tacites ».

## Construire et auditer

```bash
lake update          # resout le pin, installe le toolchain 4.35.0
lake exe cache get   # oleans Mathlib de la revision du paquet amont
lake build
```

`BusyBeaver.lean` importe `PA196` et rejoue l'audit d'axiomes sur les quatre
theoremes centraux (`machine_nonhalting`, `nonhalting_unprovable`,
`halting_unprovable`, `two_sided_independence`). Attendu : un sous-ensemble de
`propext`, `Classical.choice`, `Quot.sound` ; aucun `sorryAx`, aucun
`native_decide`.

L'import n'est pas seulement une commodite : le module amont `PA196.Audit` est un
audit **garde**. Chacun de ses `#print axioms` est precede d'un `#guard_msgs` qui
fige l'ensemble d'axiomes attendu, si bien qu'un axiome supplementaire, une preuve
`sorry` ou un changement de la confiance `native_decide` font **echouer la
compilation** de ce lake. Le garde s'execute donc avant nos propres reimpressions,
et non apres elles.

Le carnet `Complexity-08f-Independance-Arithmetique-BusyBeaver-Lean-Python` (et son jumeau
anglais) expose le theoreme et sa lecture en modeles, puis montre le build et
l'audit depuis Python — et discute le resultat sans le re-demontrer.

## Reference

- J. Chang, *Nonhalting and PA-independence for a 196-state Turing machine*,
  archive au gisement bibliographique :
  `G:\Mon Drive\MyIA\IA\Bibliographie IA\Automata\Complexity Theory and Hardness\2026 - Chang - Nonhalting and PA-independence for a 196-state Turing machine (github jamesyc-BusyBeaver, MIT, Lean formalise).pdf`
  (MIT, identite verifiee sur la premiere page).
- K. Godel, *Uber formal unentscheidbare Satze der Principia Mathematica und
  verwandter Systeme I*, 1931 — reference [2] du papier.
- Issue #27477.
