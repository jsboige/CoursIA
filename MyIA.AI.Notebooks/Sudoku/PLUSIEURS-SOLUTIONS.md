# Au-delà de la solution unique — chantier 5 (#26242)

Quelles règles restent justes quand une grille a **plusieurs solutions** ?
Première livraison (4 janvier) : la liste des règles qui supposent
l'unicité, chacune avec une grille où elle se trompe. Mesure du 2 janvier,
par `scripts/multi_solutions.py`, contre l'oracle exact (énumération des
solutions).

## Méthode

Corpus de **46 grilles à plusieurs solutions**, toutes à exactement deux
solutions (oracle complet, vérifié : énumération bornée à 64, jamais
atteinte) :

- **6 grilles à rectangle mortel** : une solution de référence, les quatre
  coins d'un rectangle mortel effacés — l'échange `a ↔ b` donne la seconde
  solution ;
- **40 grilles par effacement aléatoire** de 5 à 14 cases (graine 20270102),
  retenues quand l'énumération trouve au moins deux solutions.

Pour chaque règle des 33 de `InferenceSolver.RULE_ORDER`, le test isolé
l'applique seule sur l'état initial (`init_candidates`) et contrôle chaque
pas contre l'oracle exact : un **placement fautif** pose une valeur absente
d'une solution ; une **élimination fautive** retire une valeur présente
dans au moins une solution. La propagation complète est ensuite rejouée,
avec toutes les règles puis sans les quatre règles d'unicité.

## Les règles qui supposent l'unicité

Quatre règles sont déclarées techniques d'unicité dans leurs docstrings
et portent l'hypothèse dans leur preuve (motif mortel = seconde solution).
Mesure isolée :

| Règle | Grilles fautives (sur 46) | Témoin |
|---|---|---|
| `hidden_rectangle` | **44** | rectangle mortel `((0,3), (3,3), (0,4), (3,4))` : élimine `7` de `(3,4)`, présent dans une des deux solutions |
| `unique_rectangle` | **3** | effacement aléatoire #8 : élimine `8` de `(0,5)`, présent dans une solution |
| `avoidable_rectangle` | 0 (jamais déclenchée) | — |
| `bug_plus_one` | 0 (jamais déclenchée) | — |

Les deux dernières n'ont pas tiré sur ce corpus (motifs rares : coins
résolus pour l'une, état bivalent presque partout pour l'autre) ; leur
statut « suppose l'unicité » repose sur la preuve écrite dans le code, pas
sur un contre-exemple mesuré ici. À construire dans la mesure du 8 janvier.

Grille témoin `hidden_rectangle` (solution de référence, coins
`(0,3)`, `(3,3)`, `(0,4)`, `(3,4)` effacés) :

```
534008912672195348198342567859001423426853791713924856961537284287419635345286179
```

Grille témoin `unique_rectangle` (effacement aléatoire #8) :

```
534000902672195348198342567859001423426053791710900856061537280287419635345206079
```

Les 29 autres règles — dont `empty_rectangle`, `xy_chain`, `aic`,
`xor_coloring` — n'ont commis aucune faute isolée sur les 46 grilles :
leur argument est local (pigeonhole, chaînes alternées, coloration) et ne
pré suppose pas l'unicité.

## Où la propagation s'arrête sans l'unicité

| Jeu de règles | Pas | Fautes | Cases non résolues |
|---|---|---|---|
| Les 33 règles | 561 | **352** | 12 |
| Sans les 4 règles d'unicité | 341 | **0** | 188 |

Sans l'hypothèse d'unicité, la propagation reste saine mais s'arrête :
188 cases non résolues sur 46 grilles (en moyenne ~4 par grille — les
coins des rectangles échangeables). Avec les règles d'unicité, elle
« résout » en choisissant arbitrairement une des solutions, au prix de
352 pas fautifs. **Frontière mesurée : le jeu de règles sans unicité ne
décide pas les échanges ; il ne prétend pas non plus atteindre
l'ensemble exact des valeurs possibles — il s'arrête avant.**

## Reste (mesure du 8 janvier)

- Contre-exemples mesurés pour `avoidable_rectangle` et `bug_plus_one`
  (construction de motifs ciblés) ;
- Mesurer si le jeu sain atteint l'ensemble exact des valeurs possibles
  sur un corpus plus large (grilles à 3+ solutions, corpus `Puzzles/`) ;
- Rattacher les résultats aux chantiers 1 et 2 quand de nouvelles
  familles seront portées.

Lane: myia-po-2028:CoursIA-2
