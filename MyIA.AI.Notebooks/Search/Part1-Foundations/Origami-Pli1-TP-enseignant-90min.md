# Guide enseignant — Heuristiques, coût et effort de recherche

**TP de 90 minutes · classe hétérogène · guide avec éléments de correction**

Distribuer séparément la [fiche élève](Origami-Pli1-TP-eleve-90min.md). Question commune : pourquoi une heuristique peut-elle accélérer la recherche sans garantir un meilleur chemin ?

## Préparation

- Vérifier que Python et Jupyter fonctionnent et ouvrir [Search-03d — Weighted A*](InformedSearch/Search-03d-WeightedAstar-Python.ipynb). Prévoir le matériel en binôme et une projection. Les rappels sont [Search-02](./Search-02-Uninformed-Python.ipynb) et [Search-03](./Search-03-Informed-Python.ipynb).
- Dans un kernel neuf, exécuter les cellules `32a831be` (terrain) et `aa008f41` (algorithmes), puis `02135c13` (balayage). La grille de démonstration a la graine 42. Ne pas écraser `optimal` lorsqu'on passe à la grille de graine 0.
- Les mesures ci-dessous sont reproductibles avec l'ordre de voisins du carnet : haut, bas, gauche, droite. Les extractions comptent le but ; `best_first` peut réextraire un état. Ces nombres ne sont ni des états distincts ni des temps mesurés.

## Déroulé

| Temps | Modalité | Geste enseignant et livrable |
|---|---|---|
| 0–10 min | Individuel puis binômes | Diagnostic de la fiche élève ; recueillir les confusions entre coût, étapes et effort sans corriger immédiatement. |
| 10–20 min | Mini-cours | BFS minimise les arêtes en graphe non pondéré ; les coûts 1, 3 et 8 changent le problème. Expliquer `g`, `h` et `f = g + W × h`, puis les hypothèses d'admissibilité de Manhattan avec coût minimal 1. |
| 20–30 min | Démonstration | Exécuter les trois cellules sur graine 42 : A* coût 78 / 472 extractions ; W=3 coût 89 / 57. Faire formuler que ce contre-exemple compare à A*, pas encore à BFS. |
| 30–65 min | TP en binôme | Nouvelle grille graine 0 ; implémentation BFS, appels A* et W=12, tableau et contrôle des chemins. Aider par paliers ci-dessous. |
| 65–80 min | Mise en commun | Comparer les tableaux et demander une phrase limitée à cette instance. Contrôler les acquis avec les trois questions ci-dessous. |
| 80–90 min | Extension | Changer de graine, documenter toute variation et discuter les limites d'un seul exemple. |

## Correction du tableau : graine 0

Avec les fonctions `make_grid`, `neighbors`, `step_cost` et `best_first` des cellules citées, et le BFS ci-dessous :

| Méthode | Étapes | Coût pondéré | Extractions |
|---|---:|---:|---:|
| BFS | 48 | 132 | 523 |
| A*, W=1 | 50 | 85 | 520 |
| A* pondéré, W=12 | 62 | 145 | 129 |

BFS trouve ici un chemin de **moins d'étapes**, mais il ne minimise pas le coût pondéré. Sur cette instance, W=12 effectue moins d'extractions que BFS et renvoie un chemin à la fois plus long en étapes et plus coûteux. A* de poids 1 fournit la référence de coût optimal pour cette grille et cette heuristique ; `145 ≤ 12 × 85 = 1020`. Cette borne très large n'affirme pas que 145 est proche de l'optimum. Une exécution ne démontre pas à elle seule une garantie générale.

## Correction possible : BFS sur le terrain du carnet

À garder dans le guide ; fournir seulement le palier nécessaire à chaque binôme. Exécuter après les cellules `32a831be` et `aa008f41` :

```python
from collections import deque

def bfs_sur_grille(grid, start, goal):
    file = deque([start])
    parent = {start: None}
    extractions = 0
    while file:
        cur = file.popleft()
        extractions += 1
        if cur == goal:
            chemin = []
            while cur is not None:
                chemin.append(cur)
                cur = parent[cur]
            chemin.reverse()
            cout = sum(step_cost(grid, a, b) for a, b in zip(chemin, chemin[1:]))
            return chemin, cout, extractions
        for voisin in neighbors(grid, cur):
            if voisin not in parent:
                parent[voisin] = cur
                file.append(voisin)
    return None, float("inf"), extractions

grid0 = make_grid(ROWS, COLS, seed=0)
resultats = {
    "BFS": bfs_sur_grille(grid0, start, goal),
    "A*": best_first(grid0, start, goal, W=1),
    "W=12": best_first(grid0, start, goal, W=12),
}
for nom, (chemin, cout, extractions) in resultats.items():
    assert chemin is not None and chemin[0] == start and chemin[-1] == goal
    assert all(b in neighbors(grid0, a) for a, b in zip(chemin, chemin[1:]))
    assert cout == sum(step_cost(grid0, a, b) for a, b in zip(chemin, chemin[1:]))
    print(nom, "étapes", len(chemin) - 1, "coût", cout, "extractions", extractions)
```

Les assertions vérifient les chemins et les coûts, pas l'optimalité. Les contrôles pédagogiques sont à discuter, non à remplacer par les valeurs du tableau.

## Remédiation et différenciation

1. **File et parents difficiles :** donner l'initialisation `deque([start])` et `{start: None}` ; faire tracer deux retraits à la main. Puis fournir la fonction BFS si nécessaire, sans donner le tableau.
2. **Coût confondu avec étapes :** faire calculer à la main le coût d'un trajet à trois cases dont deux ont des coûts différents, en excluant le départ.
3. **Garantie confondue avec observation :** demander ce que change une heuristique admissible, puis distinguer « testé sur une grille » et « démontré sous hypothèses ».
4. **Binômes rapides :** changer la graine, relever les trois mesures et expliquer que les conclusions chiffrées peuvent changer ; proposer ensuite [Search-03e](./InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) pour l'optimalité d'A*.

## Contrôle des acquis : réponses attendues

- Moins d'extractions ne garantit pas un meilleur chemin : sur la graine 0, W=12 retire moins d'éléments que BFS mais son chemin coûte davantage.
- BFS minimise le nombre d'arêtes, pas le coût lorsque les traversées ont des coûts inégaux. A* avec heuristique admissible et les hypothèses du carnet sert ici de référence de coût.
- Pour `W ≥ 1`, la borne de Weighted A* requiert notamment les hypothèses du carnet sur les coûts et l'heuristique ; une seule observation conforme n'est pas une preuve générale.

## Version ramenée à 45 min

Diagnostic 5 min ; démonstration 8 min ; expérience 22 min ; restitution et contrôle 10 min. Fournir l'ossature BFS : la classe conserve la comparaison des trois algorithmes sur la même grille, la validation des chemins et la lecture des trois métriques. Sacrifier l'implémentation autonome complète et l'extension multi-graine, plutôt que le contre-exemple ou le contrôle des acquis.
