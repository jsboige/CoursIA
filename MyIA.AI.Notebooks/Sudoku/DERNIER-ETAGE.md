# Le dernier étage — chantier 2 de #26242

Programme : commentaire 8307563710 de #26242 (dispatch du 02/01). Question à
trancher : pour finir les 34 grilles que les règles nommées ne résolvent
pas, suffit-il d'allonger les chaînes, ou faut-il une famille de règles
d'une autre espèce ? Seuils posés avant les mesures : l'intuition est
confirmée si des chaînes plus longues ou plus riches résolvent au moins
30 des 34 grilles ; infirmée si une recette sans chaîne, de coût
inférieur, résout une grille qu'aucune chaîne de même coût ne résout,
sur des grilles jamais vues.

## Premier essai : la borne de la règle `aic`

La règle `aic` de `scripts/inference_trace.py` parcourt des chaînes
alternant liens forts et faibles entre candidats individuels, bornée à
neuf liens, en conservant au plus un chemin par état `(candidat, lien
suivant)`. Le script `scripts/last_layer.py` rejoue les 34 grilles
résiduelles (organe `frontier_report.residual` : 186 grilles distinctes,
152 résolues par les règles nommées) avec cette borne allongée à 11, 13
et 15 liens, sans toucher à `inference_trace.py` (fichier du chantier 1) :
`AicBoundedSolver` surcharge `_aic` avec la même construction de graphes,
seule la borne change.

## Contrôles

- **Contrôle négatif** : à 9 liens, `AicBoundedSolver` reproduit
  `InferenceSolver` à la trace près (dicts d'étapes identiques) sur la
  première grille résiduelle, et les 34 grilles restent bloquées — la
  borne de référence est bien celle du programme.
- **La borne mord** : sur les 34 grilles, la chaîne la plus longue
  atteinte passe de 10 nœuds (9 liens) à 14 nœuds (13 liens) et les
  étapes `aic` de 35 à 37. L'allongement explore bien plus loin ; il ne
  résout rien de plus.

## Résultats (02/01, `scripts/last_layer.py`)

| Borne | Résolues | Temps total (34 grilles) |
|---|---:|---:|
| 9 liens (référence) | 0/34 | — |
| 11 liens | 0/34 | — |
| 13 liens | 0/34 | — |
| 15 liens | 0/34 | — |

La table complète, grille par grille, est générée par
`python scripts/last_layer.py --write <fichier>` (temps par grille de
0,2 à 2,3 s pour les quatre bornes réunies).

## Deuxième essai : les maillons groupés

`GroupedAicSolver` généralise les liens forts, à borne de parcours
égale : la clique forte d'une cellule vaut pour tout nombre de
candidats (et non seulement pour les cellules à deux candidats) et la
clique forte d'une valeur dans une unité vaut aussi pour trois
positions (et non seulement deux) — un ensemble de trois cases qui
confine une valeur est « presque verrouillé ». Le balayage
`python scripts/last_layer.py --grouped` rejoue les 34 grilles aux
mêmes bornes.

| Borne | Résolues (groupé) | Temps total (34 grilles) |
|---|---:|---:|
| 9 liens | 9/34 | 8,6 s |
| 11 liens | 9/34 | 8,7 s |
| 13 liens | 9/34 | 8,4 s |
| 15 liens | 9/34 | 8,7 s |

Les neuf grilles résolues sont les mêmes aux quatre bornes : ce sont
toutes des grilles de `Sudoku_top95.txt`. Le regroupement débloque ;
l'allongement, une fois le regroupement en place, ne débloque plus
rien de nouveau. Le seuil de confirmation (30/34) n'est toujours pas
atteint : restent 25 grilles, dont les 7 premières du résidu
(`Sudoku_gen_difficile.txt`, `Sudoku_hardest.txt`) ne tombent ni à
borne allongée ni groupée.

## Lecture

Allonger la borne de la recherche actuelle ne débloque aucune des 34
grilles. Deux lectures possibles, que la suite du chantier départage :

1. Il manque des familles de règles (nœuds groupés, nœuds presque
   verrouillés, emboîtement) — c'est l'étape suivante du programme.
2. La borne n'est pas le vrai plafond : le parcours garde un seul chemin
   par état, donc allonger la borne approfondit le premier chemin
   découvert au lieu d'explorer les autres. Une recherche exhaustive
   bornée, plus chère, reste à mesurer avant de conclure que les
   chaînes simples sont insuffisantes.

Le seuil de confirmation (30/34) n'est pas atteint par l'allongement
seul ; le seuil d'infirmation appartient au chantier 4 (recettes sans
chaîne à coût égal). La réponse à la question attend donc la table
complète du 8 janvier.

## Suite du chantier 2

- Chaînes à nœuds groupés et à nœuds presque verrouillés. (Mesuré :
  9/34 dès 9 liens ; voir ci-dessus.)
## Troisième essai : l'emboîtement

`NestedGroupedSolver` alimente les liens forts avec les extrémités des
chaînes groupées trouvées au tour précédent, puis rejoue la grille
d'origine ; jusqu'à deux niveaux. Une solution compte seulement si la
grille finale est valide (indices respectés, unités 1-9) — un lien
dérivé mal fondé ne doit pas « résoudre ».

| Borne | Résolues (emboîté, profondeur 2) | Temps total (34 grilles) |
|---|---:|---:|
| 9 liens | 11/34 | 16,8 s |
| 11 liens | 11/34 | 16,8 s |
| 13 liens | 11/34 | 16,6 s |
| 15 liens | 11/34 | 16,6 s |

L'emboîtement ajoute deux grilles à celles du groupement seul
(`0834000000000700…` et `0203000000060080…`, toutes deux
`Sudoku_top95.txt`). Le seuil de confirmation (30/34) reste loin :
23 grilles subsistent, dont les 7 premières du résidu, qui ne
tombent à aucune des trois familles mesurées. La longueur de borne
n'a jamais fait la différence : le gain vient de la richesse des
maillons (groupement, puis emboîtement), pas de leur nombre.

- Un puis deux niveaux d'emboîtement. (Mesuré : 11/34 à 9 liens.)
- Table complète et figure le 8 janvier ; synthèse des cinq chantiers
  le 10 janvier.
