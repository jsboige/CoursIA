import Lake
open Lake DSL

/-!
# Mini-projet Lean pédagogique : optimalité de A*

Projet Lean 4 (avec Mathlib) formalisant le **théorème phare d'optimalité de A*** :
une heuristique **admissible** garantit que A* renvoie un chemin de coût optimal
(Hart, Nilsson & Raphael, 1968). Voir l'issue #4048 (roadmap #4038) et le registre
#3801 (prong B « problème non-trivial » — répond au grief « BFS vs A* dégénéré »
sur graphe à coût uniforme, où l'heuristique ne discrimine pas).

Approche : **lemme d'optimalité abstrait** (sans modéliser la file de priorité
complète), comme suggéré par #4048. Modèle : graphe pondéré dont les arcs sont
explicites (`edge : V → V → Option NNReal` : `some w` = arc existant de poids `w`,
éventuellement nul ; `none` = pas d'arc — #34880), chemins comme listes de sommets,
chemins valides (`IsValidPath`, `PathFrom`), heuristique admissible/consistante
(restreinte aux arcs existants), coût optimal `optimalCost` construit sur les chemins
valides et atteint sur type de sommets fini (`Astar/OptimalCost.lean`), `hStar` =
« vrai coût optimal restant » (borne inférieure sur le coût des chemins menant au but).
Les énoncés portent sur les chemins et le coût optimal, non sur l'algorithme de A*
(ni file de priorité, ni sommets fermés, ni condition d'arrêt ne sont modélisés).

Notebooks compagnons (`Search-2-Uninformed.ipynb` + `Search-3-Informed.ipynb`,
série Search, sous-série Part1-Foundations) : présentation pédagogique +
contre-exemple BFS-vs-A* sur graphe pondéré. Le notebook historique
`Exploration_non_informée_et_informée_intro.ipynb` (autrefois à la racine Search,
archivé en 2026-07-03 dans `archive/`) couvrait le même contenu en un document
unique. Le câblage du notebook revient au propriétaire de la série Search.
-/

package «search_lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib «Astar» where
  globs := #[.submodules `Astar]

-- Sibling pair #4980 : agrégateur racine monolingue EN `Astar_en.lean`,
-- strictement additif (mêmes imports que `Astar.lean`, ordre byte-identique).
-- Le `globs` ici est volontairement minimal (`Astar_en` sans `.*`) car
-- `Astar_en.lean` ne référence que les sous-modules `Astar.*` du FR canonique
-- (namespace `Astar_en` n'a pas de sous-modules propres — c'est un miroir pur).
@[default_target]
lean_lib «Astar_en» where
  globs := #[`Astar_en]

-- #16549 (option A, sibling Lean du carnet App-32) : ancrage Mathlib des
-- bornes de Szpiro--Pasten 2026 (factorisation admissible, identité M·φ(D) ≤ N,
-- discriminant de la courbe témoin). Module racine unique, pas de sous-modules.
@[default_target]
lean_lib «Szpiro» where
  globs := #[`Szpiro]

-- Miroir EN du module Szpiro (sibling pair #4980, miroir auto-contenu) :
-- même code byte-identique hors docstrings, namespace `Szpiro_en`.
@[default_target]
lean_lib «Szpiro_en» where
  globs := #[`Szpiro_en]
