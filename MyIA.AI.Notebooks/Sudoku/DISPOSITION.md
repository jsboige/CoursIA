# Dispositions des indices et difficulté, à nombre d'indices constant

Le carnet [21 — Mesures de difficulté](Sudoku-21-DifficultyMeasures-Python.ipynb) sépare quatre mesures
sur les grilles : la force de propagation, les décisions de recherche, le nombre d'indices et leur
répartition par bloc. Il montre que **le nombre d'indices ne prédit pas l'effort**. Il laisse une question
ouverte, celle que l'EPIC [« Corpus et difficulté »](https://github.com/jsboige/CoursIA/issues/26242) pose
explicitement : *à nombre d'indices constant, que change la disposition des indices ?*

Cette page isole cette variable. Elle ne mesure que cela, et elle publie la limite de ce qu'elle mesure.

## Ce qui est comparé

Pour une même solution complète, on pose le même nombre d'indices, mais on change **où** on les pose.
Trois régimes, définis par [`scripts/sudoku/core/clue_layout.py`](../../scripts/sudoku/core/clue_layout.py) :

| Régime | Placement des indices |
|---|---|
| `disperse` | quota par ligne, puis choix des colonnes les moins chargées, en preferring le cadre le moins chargé |
| `concentre` | indices tirés dans la plus petite région emboîtée qui en contienne assez : le coin, une bande de trois lignes, puis de cinq, puis de sept |
| `aleatoire` | tirage uniforme sur les quatre-vingt-une cases |

L'orientation de la région concentrée est **tirée au sort** à chaque placement : le régime mesure la
concentration elle-même, et non la position privilégiée d'un coin du tableau. Sans cette rotation, une
différence de résultat pourrait venir de la position et non de la concentration.

L'effort de recherche et le dénombrement des solutions sont lus dans l'organe canonique de la série —
`corpus.search_effort` et `corpus.count_solutions` — que l'organe appelle sans écrire de second solveur.

## Ce qui est mesuré, et sur quelle population

- **Population** : des grilles complètes tirées par `generation.generate_complete_grid`, puis creusées.
  Ce ne sont pas les corpus de la série : ce sont des grilles d'origine connue, dont on ne garde que le
  placement des indices.
- **Graine** : 42, pour le générateur comme pour les tirages. Rejouer la commande ci-dessous redonne les
  mêmes chiffres.
- **Taille** : six grilles, vingt-cinq placements par régime et par grille, sept nombres d'indices
  (30, 35, 40, 45, 50, 55, 60) — soit 1 050 placements par régime.
- **Mesure principale** : la part des placements que la **propagation seule** suffit à résoudre. Elle est
  définie pour *chaque* placement : aucune population n'est écartée avant la mesure.
- **Mesures secondaires** : la part des placements donnant une grille à solution unique, et l'effort
  médian de recherche. Les deux parts portent sur tous les placements tirés ; l'effort médian, sur les
  seuls placements résolus — l'effort d'un placement sans solution n'est pas défini. Le rapport de
  l'organe nomme cette population sous son tableau. Sur la plage mesurée, tous les placements sont
  résolus : les deux populations coïncident.
- **Écart entre `disperse` et `concentre`** : l'organe publie aussi, pour chaque nombre d'indices,
  l'écart des deux taux de propagation, **une valeur par grille complète** — les deux régimes y sont
  échantillonnés à partir de la même solution — sans écarter de grille.

Le conditionnement est écarté, et c'est délibéré : si l'on ne retenait que les grilles uniques, chaque
régime serait mesuré sur une population différente — un régime plus sélectif paraîtrait plus difficile
pour la seule raison qu'il a écarté davantage de grilles. Les deux parts sont donc publiées côte à côte.

## Résultat : la part des placements résolus par la seule propagation

Commande : `python scripts/sudoku/core/clue_layout.py --sweep --grids 6 --samples 25 --seed 42`.

| Indices | `disperse` | `concentre` | `aleatoire` |
|---|---|---|---|
| 30 | 4,0 % | 0,0 % | 0,0 % |
| 35 | 28,0 % | 0,0 % | 12,0 % |
| 40 | 50,0 % | 0,0 % | 31,3 % |
| 45 | 81,3 % | 0,0 % | 54,7 % |
| 50 | 91,3 % | 0,0 % | 74,0 % |
| 55 | 98,0 % | 0,0 % | 84,7 % |
| 60 | 99,3 % | 0,0 % | 98,0 % |

La lecture est nette. Un placement réparti devient résolu par la seule propagation dès que le nombre
d'indices suffit ; un placement tiré au hasard se comporte à mi-chemin ; un placement resserré **n'aboutit
jamais** par la seule propagation dans la plage mesurée.

| Indices | Effort médian `disperse` | Effort médian `concentre` | Effort médian `aleatoire` |
|---|---|---|---|
| 30 | 3 | 12 | 5 |
| 35 | 1 | 10 | 2 |
| 40 | 0,5 | 9 | 1 |
| 45 | 0 | 10 | 0 |
| 50 | 0 | 2 | 0 |
| 55 | 0 | 2 | 0 |
| 60 | 0 | 2 | 0 |

La part des placements uniques suit la même marche — elle est publiée à côté de la propagation, parce
qu'une grille que la propagation seule résout est nécessairement unique : la part des grilles **résolues
par propagation** ne peut donc pas dépasser la part des grilles uniques, et les deux colonnes se
distinguent d'un point de pourcentage au plus dans les sept points mesurés — 0,7 point au plus, à
trente-cinq indices pour le régime réparti. Un test de l'organe vérifie cette implication sur un
échantillon qui contient les deux cas : des placements résolus par la seule propagation, et des
placements qu'il a fallu chercher.

## Le mécanisme, lisible dans la disposition

La concentration ne change pas le nombre d'indices : elle retire de la contrainte une partie des unités
du tableau. Le tableau ci-dessous compte les unités **vides** — lignes ou colonnes sans aucun indice —
et l'entropie de la répartition sur les vingt-sept unités réunies.

| Indices | `disperse` — unités vides | `concentre` — unités vides | `aleatoire` — unités vides |
|---|---|---|---|
| 30 | 0,0 | 4,0 | 0,3 |
| 35 | 0,0 | 4,0 | 0,1 |
| 40 | 0,0 | 4,0 | 0,0 |
| 45 | 0,0 | 4,0 | 0,0 |
| 50 | 0,0 | 2,0 | 0,0 |
| 55 | 0,0 | 2,0 | 0,0 |
| 60 | 0,0 | 2,0 | 0,0 |

Une unité sans aucun indice n'est pas contrainte : le solveur ne peut pas la remplir par déduction. Le
lien se lit dans la colonne « retenues » de l'organe : sur les placements resserrés, la part de grilles
uniques reste nulle sur toute la plage mesurée, alors qu'elle atteint 99,3 % pour les placements répartis
à soixante indices.

Le régime resserré n'est pas le même objet d'un bout à l'autre de la plage : jusqu'à quarante-cinq
indices, les indices tiennent dans une bande de cinq lignes — quarante-cinq cases — et quatre unités
restent vides ; à partir de cinquante indices, la plus petite région qui en contienne assez est une
bande de sept lignes — soixante-trois cases — et il n'en reste que deux. La chute de l'effort médian de
10 à 2 entre ces deux points ne porte donc pas sur un régime inchangé : le nombre d'indices change, et la
région change avec lui. Le régime s'assouplit mais ne rejoint pas le tirage aléatoire, dont les unités
vides sont nulles à ces nombres d'indices.

La conséquence est un **décalage d'équivalence** : à trente indices, un placement réparti est résolu par
la seule propagation dans 4,0 % des cas ; un placement resserré n'atteint pas ce niveau dans la plage
mesurée. Resserrer ne se « rattrape » pas en ajoutant quelques indices : il faut changer de régime.

## Où la manipulation cesse d'être possible

Les régions emboîtées du régime concentré contiennent neuf, vingt-sept, quarante-cinq, soixante-trois et
quatre-vingt-une cases. Au-delà de soixante-trois indices, la plus petite région qui en contienne assez est
le tableau entier : **la concentration devient impossible**, et le régime se confondrait avec un tirage
uniforme. La dernière ligne mesurée s'arrête à soixante indices — c'est un choix de la campagne, pas la
limite de la manipulation : le régime reste concentré jusqu'à soixante-trois indices, et l'expérience ne
publie pas de point au-delà.

## Les corpus de la série, pour situer

La description des six corpus de la série — mesure **descriptive**, qui confond le nombre d'indices et
leur placement, contrairement à l'expérience ci-dessus — donne les valeurs suivantes.

| Corpus | Indices (médiane) | Entropie des lignes | Écart des cadres | Part des coins | Décisions (médiane) | Grilles à unité vide |
|---|---|---|---|---|---|---|
| `Easy51` | 28 | 0,972 | 3 | 0,44 | 0 | 12/51 |
| `hardest` | 24 | 0,976 | 2 | 0,43 | 8 | 3/11 |
| `top95` | 22 | 0,962 | 3 | 0,47 | 39 | 51/95 |
| `gen_facile` | 25 | 0,976 | 3 | 0,44 | 0 | 3/10 |
| `gen_moyen` | 28 | 0,956 | 4 | 0,43 | 2 | 4/10 |
| `gen_difficile` | 27 | 0,958 | 4 | 0,43 | 12,5 | 4/10 |

Les six corpus ont une entropie des lignes élevée — comprise entre 0,956 et 0,976 — et rien n'y ressemble
au placement resserré : dans l'expérience, celui-ci laisse quatre unités vides en moyenne jusqu'à
quarante-cinq indices, et aucun de ses placements n'est résolu par la seule propagation sur toute la plage
mesurée, là où la médiane des décisions de `Easy51` et de `gen_facile` est nulle.

Ils ne sont pas pour autant exempts d'unités vides : la dernière colonne les compte, et le compte n'est pas
nul — de 23,5 % des grilles dans `Easy51` (12 sur 51) à 53,7 % dans `top95` (51 sur 95), avec au plus
quatre unités vides sur une grille. La description **confond** le nombre d'indices et le placement : elle
ne permet donc ni d'attribuer les différences de difficulté entre corpus à la concentration, ni de les
écarter. Ce que l'on peut dire, c'est que la concentration au sens du régime resserré n'est pas ce qui
distingue ces six corpus.

## Limites annoncées

- **Association, pas causalité.** L'expérience mesure une association entre la disposition des indices et
  l'effort de recherche, sur une population qu'elle construit. Le mécanisme — les unités vides — est
  lisible et cohérent avec le résultat ; il n'est pas l'objet d'une démonstration formelle.
- **Une famille de placements, pas une mesure applicable.** « Concentré » recouvre ici des bandes de
  lignes ou de colonnes ; une autre famille de placements concentrés pourrait se comporter autrement.
- **Un solveur, pas la difficulté intrinsèque.** L'effort est celui du solveur de la série (propagation,
  puis choix MRV). Un autre solveur classerait certaines grilles différemment.
- **Population bornée.** Six grilles générées, une graine, sept nombres d'indices. Les taux publiés sont
  ceux de cet échantillon, pas des valeurs limites.

## Reproduire

```bash
python scripts/sudoku/core/clue_layout.py --sweep --grids 6 --samples 25 --seed 42
python scripts/sudoku/core/clue_layout.py --corpus --grids 1 --samples 2 --seed 42
python -m pytest scripts/sudoku/tests/test_core_clue_layout.py -q
```

Les tests de l'organe (`scripts/sudoku/tests/test_core_clue_layout.py`) vérifient notamment que les
compteurs portent des **nombres d'indices** et non des sommes de valeurs, que la concentration est
séparable du placement réparti, que l'orientation de la région varie, que la mesure principale est
définie pour chaque placement, que la propagation seule implique l'unicité — sur un échantillon qui
contient aussi des placements qu'il a fallu chercher —, que l'écart apparié garde chaque grille, et que le
comptage des grilles à unité vide des corpus est publiable.
