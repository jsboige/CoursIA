/-!
# Astar — racine du sous-lac `search_lean` (A* optimalité)

Agrégateur canonique français du sous-lac `search_lean` (namespace `Astar`).
Regroupe les briques de la formalisation en Lean 4 / Mathlib 4 de
l'**optimalité de A*** sous heuristique admissible (Hart, Nilsson & Raphael,
1968).

## Contenu du sous-lac

- `Astar.Graph` — modèle abstrait : graphe orienté pondéré à arêtes
  non-négatives (`NNReal`), **arcs existants distincts du poids nul**
  (`edge : V → V → Option NNReal`, `HasArc`, `cost`), chemins comme listes
  de sommets, coût d'un chemin comme somme des poids des arcs consécutifs ;
  `PathFrom` ne porte que sur les chemins **valides**.
- `Astar.Heuristic` — définitions centrales : heuristique `h : V → NNReal`,
  « vrai coût optimal restant » `hStar`, conditions d'**admissibilité**
  (`h ≤ hStar`) et de **consistance** (relaxation de Bellman restreinte aux
  arcs existants, `h n ≤ cost n n' + h n'`).
- `Astar.Optimality` — théorème phare (registre **#3801** prong B « problème
  non-trivial », cf. aussi **#4048** et la roadmap **#4038**) : sous
  heuristique admissible, la borne en `f = g + h` reste sous le coût optimal
  en tout point d'un chemin optimal. Formalisé par un **lemme abstrait
  d'optimalité**, sans modéliser la file de priorité complète.
- `Astar.OptimalCost` — le **coût optimal** (`optimalCost`) comme borne
  inférieure des coûts des chemins valides : existence, **atteinte** par un
  chemin quand le type des sommets est fini (`exists_optimal_pathFrom`), et
  borne inférieure pour un suffixe (`optimal_suffix_le`).
- `Astar.Consistency` — pont localité/globalité : la **consistance**
  (condition locale par arc) **implique l'admissibilité** (condition globale
  par chemin), par **téléscopage** le long des arcs ; porte aussi la borne
  en `g + h` sans `hStar` (`consistent_prefix_bound`).
- `Astar.Examples` — témoins contrôlés sur un graphe à trois sommets :
  arc absent rejeté, arc de poids nul accepté, but inatteignable, et
  consistance restreinte aux arcs existants.

- `Astar.SearchState` — relation de transitions partielle : sélection minimale
  en `g + h`, frontière, sommets fermés et arrêt ; préservation de la validité
  des chemins et de leur coût sur toute exécution finie.
- `Astar.Termination` — terminaison de la variante `graphNoReopen` sur un type
  de sommets fini, par mesure lexicographique (indicateur d'arrêt, déficit de
  fermeture, longueur de la frontière).

## Portée

Le modèle opérationnel est relationnel et partiel : il ne fournit ni file
exécutable ni preuve de complétude ou d'optimalité. La variante avec réouverture
ne compare pas encore les meilleurs coûts connus. La terminaison est démontrée
pour `graphNoReopen` (`Astar.Termination`), pas pour `tree` ni `graphReopen`.

## Convention i18n #4980 (sibling pair)

Le sous-lac applique la convention ratifiée 2026-07-04 par ai-01 :
**FR canonique + EN sibling `_en.lean` par module**, namespace distinct
(`Astar` ↔ `Astar_en`) pour éviter toute collision de noms. Le présent
fichier (`Astar.lean`) est la racine canonique française ; son jumeau
monolingue anglais `Astar_en.lean` est strictement additif (mêmes imports,
même ordre, imports byte-identiques au bit près).

Une companion markdown `Astar.en.md` complète la documentation par une
traduction anglaise narrative hors-compilation (option B #4980, pilote
`sudoku_lean` PR #4998).

## Notebooks compagnons

Série `Search/Part1-Foundations/` :

- `Search-2-Uninformed.ipynb` — recherche non informée (DFS, BFS, UCS)
  avec **contre-exemple BFS-vs-UCS** motivant l'apport de A*.
- `Search-3-Informed.ipynb` — heuristiques admissibles/consistantes et
  garantie d'optimalité, en regard direct avec les preuves `Astar.Optimality`
  et `Astar.Consistency`.
-/

import Astar.Graph
import Astar.Heuristic
import Astar.Optimality
import Astar.OptimalCost
import Astar.Consistency
import Astar.Examples
import Astar.SearchState
import Astar.Termination
