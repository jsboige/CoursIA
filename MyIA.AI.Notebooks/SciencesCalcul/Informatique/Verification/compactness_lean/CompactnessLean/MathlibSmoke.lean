import Mathlib.ModelTheory.Satisfiability

/-!
# Le théorème de compacité, tel que Mathlib le porte

Témoin d'existence : le carnet VERIF-09 cite
`FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`
(`Mathlib/ModelTheory/Satisfiability.lean:100`). Ce module ne prouve
rien de neuf : il importe la déclaration et l'affiche, pour que le
compilateur — pas la mémoire du rédacteur — certifie que le nom existe
au rev épinglé. Si le nom dérive, le build casse, pas la prose.
-/

#check @FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
