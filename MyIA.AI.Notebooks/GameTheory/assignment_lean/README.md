# assignment_lean — Problème d'affectation (Kuhn-Munkres)

Lake compagnon du notebook [Coalitions-04-Munkres-Affectation-Python.ipynb](../Coalitions/Coalitions-04-Munkres-Affectation-Python.ipynb), hommage à James R. Munkres (1930-2026) — issue #12598 (1/3).

Il formalise la **charpente de correction** de la méthode hongroise (Kuhn 1955, Munkres 1957) :

| Module | Contenu |
|---|---|
| `Assignment/Definitions.lean` | Matrice de coûts, matching parfait (permutation), valeur, optimalité |
| `Assignment/Duality.lean` | Potentiels duaux `u`/`v`, réalisabilité duale, **dualité faible** |
| `Assignment/Optimality.lean` | Certificat d'optimalité à **gap nul** (+ lemme des arêtes d'égalité) |
| `Assignment/KuhnMunkres.lean` | Graphe d'égalité, **invariant de sortie**, **resserrement hongrois** préserve la réalisabilité duale |
| `Assignment/Counting.lean` | Compter les couplages parfaits : **pont permanent ↔ cardinal** (organe Mathlib `Matrix.permanent`, organ-first) |

Chaque module a son sibling `_en` (docstrings anglaises, namespace `Assignment_en`) — convention i18n EPIC #4980.

## Comment lire ce README — qui peut vérifier le coût annoncé ?

Deux équipes doivent affecter les mêmes personnes aux mêmes tâches. L’une fournit la permutation qu’elle a trouvée, l’autre un nombre par personne et un nombre par tâche. Pour chaque couple possible, additionnez les deux nombres et vérifiez que la somme ne dépasse pas le coût de ce couple.

Toute affectation complète utilise chaque personne et chaque tâche une fois. En additionnant les inégalités choisies, vous obtenez donc toujours la même borne inférieure. Si toutes les affectations élémentaires retenues par la première équipe réalisent l’égalité, personne ne peut produire une permutation moins chère. Recherchez les deux témoins dans [le calcul de Munkres](../Coalitions/Coalitions-04-Munkres-Affectation-Python.ipynb).

## Théorèmes

- `weak_duality` — toute affectation est au-dessus de la valeur duale (reindexation le long de la permutation + monotonie terme à terme).
- `dualValue_eq_of_edges` — toutes les arêtes du matching d'égalité ⇒ valeurs primale et duale coïncident.
- `optimality_of_zero_gap` — dual réalisable + gap nul ⇒ optimal. C'est le triple test du notebook Coalitions-04 (ancien GT-27) (section 3) devenu preuve noyau.
- `kuhn_munkres_correct` — assemblage : dual réalisable + arêtes toutes d'égalité ⇒ optimal (invariant de sortie de l'algorithme).
- `card_eq_permanent` — le permanent (Mathlib) de la matrice d'adjacence 0/1 égale le cardinal des couplages parfaits du graphe biparti. Point d'entrée local des familles openai/math 113 (comptage #P) et 126 (clôture SDP), Pli 6 de #19898.
- `dualFeasible_tighten` — le resserrement `u += δ` / `v -= δ` (δ = min marge sur les arêtes sortantes) préserve la réalisabilité duale. C'est l'étape qui, répétée, fait croître le graphe d'égalité jusqu'à l'augmentation.

## Approfondissements — lire la preuve à l’envers

Partez de `kuhn_munkres_correct` dans [le carnet Lean](../Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb). Retrouvez l’égalité des valeurs, puis la dualité faible. La permutation intervient pour faire apparaître chaque terme une seule fois. Remplacez-la par une fonction qui affecte deux personnes à la même tâche. Où le raisonnement s’arrête-t-il ? Cet exercice explique le rôle exact de l’hypothèse de bijection et la différence entre la vérification d’une sortie et celle du programme qui la calcule.

## Hors scope (délibéré)

Preuve de terminaison et complexité O(n³) (Edmonds-Karp/Tomizawa) — la correction structurelle par dualité suffit au propos (cf issue). Le pont Shapley-Shubik (cœur = polytope dual) est traité numériquement dans le notebook ; sa formalisation coopérative vivrait dans `game_theory_lean/CooperativeGames/`.

## Build

Toolchain v4.33.0, Mathlib épinglée `db584cd6d46c` (cache local). `lake build Assignment` (WSL + elan, cf `docs/reference/kernels-runtime.md`).

## Voir aussi

- [Coalitions-05-Lean-Affectation-Lean.ipynb](../Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb) — le carnet qui importe ce lake : il en vérifie les déclarations dans des cellules Lean (certificat d'optimalité, lemme de resserrement, `#print axioms`).
- [Complexity-05-CountingHarder-Permanent-Python.ipynb](../../SciencesCalcul/Informatique/Complexity/Complexity-05-CountingHarder-Permanent-Python.ipynb) — la permanente et sa #P-difficulté (Valiant) : le nombre que `card_eq_permanent` relie au permanent est difficile à calculer en général, alors que l'affectation optimale se trouve en temps polynomial ; [Complexity-05b](../../SciencesCalcul/Informatique/Complexity/Complexity-05b-AaronsonArkhipov-PermanenteBosonSampling-Python.ipynb) en donne la formule de Ryser.
- [ANALYSE-12-Comptage-Matching-Lean-Python.ipynb](../../SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb) — le même pont permanente ↔ couplages, lu depuis la série Analyse.
- [Sudoku-15-Infer-Python.ipynb](../../Sudoku/Sudoku-15-Infer-Python.ipynb) — l'affectation hongroise comme message max-product exact d'un facteur *AllDiff* d'arité 9, la permanente de Ryser comme message sum-product.
- [Sudoku-15-Infer-CSharp.ipynb](../../Sudoku/Sudoku-15-Infer-CSharp.ipynb) — le jumeau Infer.NET du carnet précédent : le Kuhn-Munkres de la v4 comme message max-product, la permanente de Ryser comme message sum-product, sur les mêmes corpus.
- [Complexity-05c-Permanente-Circuits-Arithmetiques-VP-VNP-Python.ipynb](../../SciencesCalcul/Informatique/Complexity/Complexity-05c-Permanente-Circuits-Arithmetiques-VP-VNP-Python.ipynb) — `card_eq_permanent` lu depuis le modèle des circuits arithmétiques : la permanente s'y évalue comme un polynôme, et le signe qui la sépare du déterminant disparaît en caractéristique 2, où les deux sont le même polynôme.
