# Pli 1 — Pourquoi une heuristique accélère sans garantir un meilleur chemin

**Fiche apprenant (45 minutes, seul)** · Issue #34970, Epic Origami #32596 · Série Search, Partie 1 — Fondements.

## Avant de commencer : diagnostic (2 minutes)

Réponds par écrit, sans ouvrir les carnets :

1. Que mesure le nombre de nœuds développés ? Que mesure le coût d'un chemin ?
2. Si une recherche développe moins de nœuds, son chemin est-il forcément meilleur ?
3. Une heuristique « admissible » (qui sous-estime toujours la distance restante) garantit-elle quoi, exactement ?

Conserve tes réponses : le contrôle des acquis (fin de fiche) y reviendra.

## Le parcours (43 minutes)

| # | Temps | Carnet | Pourquoi ce carnet, ici |
|---|---:|---|---|
| 1 | 10 min | [Search-02-Uninformed-Python.ipynb](Search-02-Uninformed-Python.ipynb) | La référence aveugle : BFS/Dijkstra trouvent le meilleur chemin sans aucune information sur le but. C'est le prix de la garantie. |
| 2 | 13 min | [Search-03-Informed-Python.ipynb](Search-03-Informed-Python.ipynb) | L'heuristique admissible (Manhattan) guide la recherche : moins de nœuds, même garantie d'optimalité. |
| 3 | 20 min | [Search-03d-WeightedAstar-Python.ipynb](Search-03d-WeightedAstar-Python.ipynb) | Le compromis mesuré : le poids `W` de l'heuristique achète de la vitesse contre la garantie. C'est le cœur de la question du pli. |

Tu peux sauter le carnet 2 si tu sais déjà ce qu'est une heuristique admissible : le carnet 3 suppose la notion, pas la démarche.

## Le contre-exemple, mesuré

Sur la grille 25×25 de graine 42 du carnet 3 (coûts contrastés : route 1, herbe 3, marécage 8, murs infranchissables), les sorties commitées donnent :

| Algorithme | Coût du chemin | Nœuds développés | Garantie |
|---|---:|---:|---|
| A\* (`W = 1`, admissible) | **78** (optimal) | 472 | optimalité garantie |
| Weighted A\* (`W = 2`) | 78 | 80 | coût ≤ 2 × optimal |
| Weighted A\* (`W = 3`) | 89 | 57 | coût ≤ 3 × optimal |
| Greedy (`f = h`, `g` ignoré) | **143** (1,83 × optimal) | 60 | aucune borne |

Source : `Search-03d-WeightedAstar-Python.ipynb`, cellule `aa008f41` (repères A\* / Greedy) et cellule `02135c13` (balayage de `W`).

La lecture est double : `W = 2` divise les nœuds par presque 6 **sans perdre l'optimalité sur cette instance** ; `W = 3` en gagne encore un peu et perd 11 points de coût. Greedy est le plus rapide et le pire : foncer vers le but ne dit rien du prix du trajet. L'accélération vient de la confiance accordée à l'heuristique, pas d'une meilleure preuve.

## Exercice réel (intégré au carnet 3)

Dans la cellule `aa008f41`, modifie le poids de `best_first` pour `W = 4` et relance : note le coût et le nombre de nœuds. La borne théorique (`coût ≤ W × optimal`) tient-elle ? Le coût augmente-t-il forcément quand `W` augmente ? Compare avec `W = 3` et `W = 5` du balayage : la courbe n'est pas monotone en général, elle l'est ici par accident d'instance.

## Contrôle des acquis (2 minutes)

Reprends tes trois réponses du diagnostic et tranche :

1. Moins de nœuds = meilleur chemin ? Non : Greedy en développe 60 contre 472 et rend un chemin 1,83 fois plus cher.
2. L'admissibilité garantit quoi ? L'optimalité à `W = 1`. Dès que `W > 1`, la garantie devient une borne, pas une égalité.
3. Quelle différence entre `W` grand et Greedy ? `W` garde une borne (`coût ≤ W × optimal`) ; Greedy (`g` ignoré) n'en a aucune.

## Réduction de moitié (22 minutes)

Si tu n'as que 22 minutes : carnet 2 en diagonale (section heuristique admissible), puis suis dans le carnet 3 les cellules `32a831be` → `aa008f41` → `02135c13` seulement. Ce qui est conservé : la définition de l'admissibilité et le tableau mesuré. Ce qui est perdu : la construction du terrain et la visualisation des chemins — l'assistant peut les régénérer à la demande, mais la mesure du compromis ne se présume pas.

## Suite

- La preuve formelle d'optimalité : [Search-03e-AStar-Optimality-Lean-Python.ipynb](Search-03e-AStar-Optimality-Lean-Python.ipynb).
- Le TP enseignant de 90 minutes (même question, production différente) : tranche suivante de #34970.
- La version guidée par IA de cette fiche : Epic Origami #32596.
