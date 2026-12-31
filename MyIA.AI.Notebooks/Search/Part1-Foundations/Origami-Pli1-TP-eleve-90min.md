# TP — Une heuristique rapide trouve-t-elle toujours le meilleur chemin ?

**Fiche élève · 90 minutes · travail en binôme**

## Objectifs et matériel

Vous allez distinguer le nombre d'étapes d'un chemin, son coût et le travail de recherche ; comparer BFS, A* et A* pondéré sur une même grille ; puis discuter une garantie. Il faut Python et le carnet [Search-03d — Weighted A*](InformedSearch/Search-03d-WeightedAstar-Python.ipynb). Les rappels se trouvent dans [Search-02 — recherche non informée](./Search-02-Uninformed-Python.ipynb) et [Search-03 — recherche informée](./Search-03-Informed-Python.ipynb).

**Production attendue :** un tableau de mesures reproductibles, un chemin vérifié et une conclusion argumentée. Gardez cette fiche séparée du guide enseignant.

## 1. Diagnostic individuel — 10 min

Sans lancer de programme, répondez en deux phrases :

1. Un chemin avec moins d'étapes a-t-il nécessairement un coût inférieur sur un terrain pondéré ?
2. Moins d'extractions de la file garantissent-elles une meilleure solution ?
3. Quel rôle joue une heuristique dans A* ? Que pensez-vous qu'il se passe si on multiplie cette heuristique par 12 ?

Comparez ensuite vos réponses en binôme ; notez un point de désaccord à vérifier.

## 2. Repères et démonstration — 20 min

L'enseignant présente BFS, A* et `f = g + W × h`, puis exécute les cellules `32a831be`, `aa008f41` et `02135c13` de Search-03d, dans cet ordre. Sur le terrain à coûts différents, notez ce que signifient :

- **étapes** : nombre d'arêtes du chemin ;
- **coût** : somme des coûts des cases traversées après le départ ;
- **extractions** : nombre de retraits de la file, éventuellement plusieurs pour un même état.

Pourquoi ne faut-il pas appeler ces trois nombres « longueur » sans préciser l'unité ?

## 3. Expérience guidée — 35 min

1. Exécutez les cellules `32a831be` et `aa008f41` du carnet sans modifier leur code. Créez une nouvelle cellule **après** ces définitions. Construisez une nouvelle instance : `grid0 = make_grid(ROWS, COLS, seed=0)`. Les variables `start` et `goal` sont inchangées.
2. Implémentez BFS sur `grid0` avec `neighbors(grid0, cur)`, une file FIFO (`collections.deque`) et un dictionnaire de parents. Marquez un état comme découvert lors de son ajout à la file ; comptez chaque retrait, **y compris le but**. Reconstruisez le chemin de départ à but. Calculez son coût avec `step_cost` sur chaque paire consécutive ; ne comptez pas la case de départ.
3. Sur **la même** instance, appelez `best_first(grid0, start, goal, W=1)` puis `best_first(grid0, start, goal, W=12)`. Pour chaque chemin, comptez les étapes avec `len(path) - 1`. Ne remplacez pas la variable `optimal` du carnet : les mesures de ce TP concernent une autre grille.
4. Complétez le tableau suivant et vérifiez que les chemins commencent à `start`, finissent à `goal`, et que leurs cases successives sont voisines et franchissables.

| Méthode | Étapes | Coût pondéré | Extractions |
|---|---:|---:|---:|
| BFS |  |  |  |
| A*, W=1 |  |  |  |
| A* pondéré, W=12 |  |  |  |

5. Comparez les trois colonnes. Quelle méthode a le moins d'étapes ? Le plus faible coût ? Le moins d'extractions ? La réponse est-elle la même pour les trois questions ? Comparez aussi `coût(W=12)` avec `12 × coût(W=1)`.

**Aide si besoin :** commencez par une file contenant seulement `start` et `parent = {start: None}`. Quand le but est retiré, remontez les parents, puis inversez la liste. Une file vide sans but signifie qu'aucun chemin n'a été trouvé.

## 4. Mise en commun et contrôle des acquis — 15 min

Présentez votre tableau et une phrase qui commence par « Sur cette instance… ». Expliquez pourquoi BFS n'est pas la référence du coût optimal quand les coûts sont différents. Dans quelles conditions la borne `coût ≤ W × coût optimal` de Weighted A* s'applique-t-elle ? Un résultat qui respecte cette borne prouve-t-il que l'algorithme la respecte sur tous les graphes ?

Reprenez vos trois réponses initiales et corrigez-les. Remettez le tableau, les vérifications de chemin et votre conclusion.

## 5. Extension — 10 min

Recommencez sur une autre graine avec les mêmes trois algorithmes. La méthode la plus rapide en nombre d'extractions donne-t-elle encore le chemin le plus coûteux ? Notez l'instance et les trois mesures ; ne généralisez pas à partir d'une seule exécution. Pour la preuve d'optimalité d'A*, voir [Search-03e](./InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb).

## Si la séance est réduite à 45 min

Gardez le diagnostic individuel (5 min), une démonstration des cellules du carnet (8 min), l'expérience sur la graine 0 en utilisant l'ossature BFS fournie par l'enseignant (22 min) et le contrôle des acquis (10 min). On conserve la comparaison sur le même terrain et la distinction coût/étapes/extractions ; on abandonne la seconde graine et l'implémentation autonome complète de BFS.
